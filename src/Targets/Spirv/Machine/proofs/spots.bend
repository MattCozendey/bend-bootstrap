# Code of a lane that reads the words that it wrote
# =================================================
#
# ./rows.bend runs a code by computing it, as long as each place is a number. A word behind the machine of a lane is at rel + i, and nobody knows rel, so the computation does not see which
# of its writes a code reads. Here a place has a name: the word i of a buffer, or the word i behind the machine. The words that the buffers had before are a list too (ks). LAW run: Row computes
# what a code does. A question is answered by what it computes to.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../../Build/proofs/lanes_steps.bend as Ls
import ./writes.bend as W
import ./lets.bend as L
import ./stores.bend as St
import ./rows.bend as Ro

def MU() -> Data:
  Maybe<&2, U32>

# Places
# ------

type Spot is Data:
  # the word i
  Spot.at{i: U32}
  # the word i behind the machine
  Spot.link{i: U32}

# the word x at p, in the buffer b
type Fact is Data:
  Fact{b: U32, p: Spot, x: U32}

def Facts() -> Data:
  List<&2, Fact>

def Spot.num(p: Spot, rel: U32) -> U32:
  match p:
    case Spot.at{i}:
      i
    case Spot.link{i}:
      U32.add(rel, i)

def To(fs: Facts(), +rel: U32) -> St.Stores():
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{b, p, x}, rest}:
      Con{St.Store{b, Spot.num(p, rel), x}, To(rest, rel)}

# i is one of the first 128 words: they are in no slice of links
def Low(+i: U32) -> Bool:
  L.In(128n, 0, i)

# whether two places are one, when that can be said
def Spot.same(p: Spot, q: Spot) -> Maybe<&2, Bool>:
  match p q:
    case Spot.at{+i} Spot.at{+j}:
      Some{U32.is_eq(i, j)}
    case Spot.link{+i} Spot.link{+j}:
      Some{U32.is_eq(i, j)}
    case Spot.at{+i} Spot.link{+j}:
      Bool.pick(Maybe<&2, Bool>, Bool.and(Bool.not(U32.is_le(128, i)), Low(j)), Some{False{}}, None{})
    case Spot.link{+i} Spot.at{+j}:
      Bool.pick(Maybe<&2, Bool>, Bool.and(Bool.not(U32.is_le(128, j)), Low(i)), Some{False{}}, None{})

# the words from the link j on, n of them, are after the first 128
def Far(n: Nat, +j: U32, +rel: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({U32.is_le(128, U32.add(rel, j)) == True{} : Bool}, Far(p, U32.inc(j), rel))

def far.if(b: Bool, +p: Nat, +j: U32, +rel: U32, +i: U32, e: {U32.is_eq(j, i) == b : Bool}, a: {U32.is_le(128, U32.add(rel, j)) == True{} : Bool}, g: L.Yes(Bool.or(b, L.In(p, U32.inc(j), i))),
  next: L.Yes(L.In(p, U32.inc(j), i)) -> {U32.is_le(128, U32.add(rel, i)) == True{} : Bool}) -> {U32.is_le(128, U32.add(rel, i)) == True{} : Bool}:
  match b:
    case True{}:
      %No.eq.of(j, i, e) : {U32.is_le(128, U32.add(rel, _)) == True{} : Bool}
      a
    case False{}:
      next(g)

def far.in(n: Nat, +j: U32, +rel: U32, +i: U32, f: Far(n, j, rel), g: L.Yes(L.In(n, j, i))) -> {U32.is_le(128, U32.add(rel, i)) == True{} : Bool}:
  match n f:
    case 0n _:
      K.ff({U32.is_le(128, U32.add(rel, i)) == True{} : Bool}, g)
    case 1n+(+p) Tuple{a, +r}:
      far.if(U32.is_eq(j, i), p, j, rel, i, {==}, a, g, h => far.in(p, U32.inc(j), rel, i, r, h))

def apart.if(b: Bool, +x: U32, +i: U32, h: {U32.is_le(128, x) == True{} : Bool}, low: {U32.is_le(128, i) == False{} : Bool}, e: {U32.is_eq(x, i) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, U32.is_le(128, i), False{}, Equal.sym(Bool, U32.is_le(128, i), True{}, (%No.eq.of(x, i, e) : {U32.is_le(128, _) == True{} : Bool}; h)), low)
    case False{}:
      {==}

def apart(+x: U32, +i: U32, h: {U32.is_le(128, x) == True{} : Bool}, low: {U32.is_le(128, i) == False{} : Bool}) -> {U32.is_eq(x, i) == False{} : Bool}:
  apart.if(U32.is_eq(x, i), x, i, h, low, {==})

def link.eq.if(b: Bool, +rel: U32, +i: U32, +j: U32, +e: {U32.is_eq(i, j) == b : Bool}) -> {U32.is_eq(U32.add(rel, i), U32.add(rel, j)) == b : Bool}:
  match b:
    case True{}:
      %No.eq.of(i, j, e) : {U32.is_eq(U32.add(rel, i), U32.add(rel, _)) == True{} : Bool}
      No.eq.same(U32.add(rel, i))
    case False{}:
      Ls.far(rel, i, j, e)

def cross(ok: Bool, +rel: U32, +i: U32, +j: U32, +b: Bool, +f: Far(128n, 0, rel), +e: {Bool.and(Bool.not(U32.is_le(128, i)), Low(j)) == ok : Bool}, h: {Bool.pick(Maybe<&2, Bool>, ok, Some{False{}}, None{}) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(U32.add(rel, j), i) == b : Bool}:
  match ok:
    case True{}:
      %K.some.inj(Bool, False{}, b, h) : {U32.is_eq(U32.add(rel, j), i) == _ : Bool}
      apart(U32.add(rel, j), i, far.in(128n, 0, rel, j, f, K.and.r(Bool.not(U32.is_le(128, i)), Low(j), e)), St.not.false(U32.is_le(128, i), K.and.l(Bool.not(U32.is_le(128, i)), Low(j), e)))
    case False{}:
      K.none.some(Bool, {U32.is_eq(U32.add(rel, j), i) == b : Bool}, b, h)

def same(p: Spot, q: Spot, +rel: U32, +b: Bool, +f: Far(128n, 0, rel), h: {Spot.same(p, q) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(Spot.num(p, rel), Spot.num(q, rel)) == b : Bool}:
  match p q:
    case Spot.at{+i} Spot.at{+j}:
      K.some.inj(Bool, U32.is_eq(i, j), b, h)
    case Spot.link{+i} Spot.link{+j}:
      link.eq.if(b, rel, i, j, K.some.inj(Bool, U32.is_eq(i, j), b, h))
    case Spot.at{+i} Spot.link{+j}:
      No.eq.sym(U32.add(rel, j), i, b, cross(Bool.and(Bool.not(U32.is_le(128, i)), Low(j)), rel, i, j, b, f, {==}, h))
    case Spot.link{+i} Spot.at{+j}:
      cross(Bool.and(Bool.not(U32.is_le(128, j)), Low(i)), rel, j, i, b, f, {==}, h)

# Reading
# -------

def Look.at(b: Bool, s: Maybe<&2, Bool>, x: U32, r: MU()) -> MU():
  match b s:
    case False{} _:
      r
    case True{} Some{True{}}:
      Some{x}
    case True{} Some{False{}}:
      r
    case True{} None{}:
      None{}

# the last word that fs has at p in the buffer b, else r
def Look(fs: Facts(), +b: U32, +p: Spot, r: MU()) -> MU():
  match fs:
    case Nil{}:
      r
    case Con{Fact{c, q, x}, rest}:
      Look.at(U32.is_eq(c, b), Spot.same(q, p), x, Look(rest, b, p, r))

# the buffers bs have the words ks
def Table(ks: Facts(), +rel: U32, +bs: Mm.Buffers) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Fact{b, p, x}, rest}:
      K.P2({Me.Read(bs, b, Spot.num(p, rel)) == Some{x} : MU()}, Table(rest, rel, bs))

def put.if(b: Bool, s: Maybe<&2, Bool>, +c: U32, +q: Spot, +x: U32, +b2: U32, +p: Spot, +rel: U32, +y: U32, +r: MU(), +g: MU(), +f: Far(128n, 0, rel), +eb: {U32.is_eq(c, b2) == b : Bool}, +es: {Spot.same(q, p) == s : Maybe<&2, Bool>},
  h: {Look.at(b, s, x, r) == Some{y} : MU()}, next: {r == Some{y} : MU()} -> {g == Some{y} : MU()}) -> {Bool.pick(MU(), Bool.and(U32.is_eq(c, b2), U32.is_eq(Spot.num(q, rel), Spot.num(p, rel))), Some{x}, g) == Some{y} : MU()}:
  match b s:
    case False{} _:
      %Equal.sym(Bool, U32.is_eq(c, b2), False{}, eb) : {Bool.pick(MU(), Bool.and(_, U32.is_eq(Spot.num(q, rel), Spot.num(p, rel))), Some{x}, g) == Some{y} : MU()}
      next(h)
    case True{} Some{True{}}:
      %Equal.sym(Bool, U32.is_eq(c, b2), True{}, eb) : {Bool.pick(MU(), Bool.and(_, U32.is_eq(Spot.num(q, rel), Spot.num(p, rel))), Some{x}, g) == Some{y} : MU()}
      %Equal.sym(Bool, U32.is_eq(Spot.num(q, rel), Spot.num(p, rel)), True{}, same(q, p, rel, True{}, f, es)) : {Bool.pick(MU(), _, Some{x}, g) == Some{y} : MU()}
      h
    case True{} Some{False{}}:
      %Equal.sym(Bool, U32.is_eq(c, b2), True{}, eb) : {Bool.pick(MU(), Bool.and(_, U32.is_eq(Spot.num(q, rel), Spot.num(p, rel))), Some{x}, g) == Some{y} : MU()}
      %Equal.sym(Bool, U32.is_eq(Spot.num(q, rel), Spot.num(p, rel)), False{}, same(q, p, rel, False{}, f, es)) : {Bool.pick(MU(), _, Some{x}, g) == Some{y} : MU()}
      next(h)
    case True{} None{}:
      K.none.some(U32, {Bool.pick(MU(), Bool.and(U32.is_eq(c, b2), U32.is_eq(Spot.num(q, rel), Spot.num(p, rel))), Some{x}, g) == Some{y} : MU()}, y, h)

# LEMMA: what the writes say
def look(fs: Facts(), +b: U32, +p: Spot, +rel: U32, +bs: Mm.Buffers, +y: U32, +r: MU(), +f: Far(128n, 0, rel), h: {Look(fs, b, p, r) == Some{y} : MU()}, next: {r == Some{y} : MU()} -> {Me.Read(bs, b, Spot.num(p, rel)) == Some{y} : MU()}) ->
  {St.Get(To(fs, rel), bs, b, Spot.num(p, rel)) == Some{y} : MU()}:
  match fs:
    case Nil{}:
      next(h)
    case Con{Fact{+c, +q, +x}, +rest}:
      put.if(U32.is_eq(c, b), Spot.same(q, p), c, q, x, b, p, rel, y, Look(rest, b, p, r), St.Get(To(rest, rel), bs, b, Spot.num(p, rel)), f, {==}, {==}, h, g => look(rest, b, p, rel, bs, y, r, f, g, next))

def table.if(b: Bool, s: Maybe<&2, Bool>, +c: U32, +q: Spot, +x: U32, +b2: U32, +p: Spot, +rel: U32, +y: U32, +r: MU(), +bs: Mm.Buffers, +f: Far(128n, 0, rel), +eb: {U32.is_eq(c, b2) == b : Bool}, +es: {Spot.same(q, p) == s : Maybe<&2, Bool>},
  h: {Look.at(b, s, x, r) == Some{y} : MU()}, a: {Me.Read(bs, c, Spot.num(q, rel)) == Some{x} : MU()}, next: {r == Some{y} : MU()} -> {Me.Read(bs, b2, Spot.num(p, rel)) == Some{y} : MU()}) -> {Me.Read(bs, b2, Spot.num(p, rel)) == Some{y} : MU()}:
  match b s:
    case False{} _:
      next(h)
    case True{} Some{True{}}:
      %h : {Me.Read(bs, b2, Spot.num(p, rel)) == _ : MU()}
      %No.eq.of(c, b2, eb) : {Me.Read(bs, _, Spot.num(p, rel)) == Some{x} : MU()}
      %No.eq.of(Spot.num(q, rel), Spot.num(p, rel), same(q, p, rel, True{}, f, es)) : {Me.Read(bs, c, _) == Some{x} : MU()}
      a
    case True{} Some{False{}}:
      next(h)
    case True{} None{}:
      K.none.some(U32, {Me.Read(bs, b2, Spot.num(p, rel)) == Some{y} : MU()}, y, h)

# LEMMA: what the buffers had
def table(ks: Facts(), +b: U32, +p: Spot, +rel: U32, +bs: Mm.Buffers, +y: U32, +f: Far(128n, 0, rel), t: Table(ks, rel, bs), h: {Look(ks, b, p, None{}) == Some{y} : MU()}) -> {Me.Read(bs, b, Spot.num(p, rel)) == Some{y} : MU()}:
  match ks t:
    case Nil{} _:
      K.none.some(U32, {Me.Read(bs, b, Spot.num(p, rel)) == Some{y} : MU()}, y, h)
    case Con{Fact{+c, +q, +x}, +rest} Tuple{a, +t1}:
      table.if(U32.is_eq(c, b), Spot.same(q, p), c, q, x, b, p, rel, y, Look(rest, b, p, None{}), bs, f, {==}, {==}, h, a, g => table(rest, b, p, rel, bs, y, f, t1, g))

def Get(+ws: Facts(), +ks: Facts(), +b: U32, +p: Spot) -> MU():
  Look(ws, b, p, Look(ks, b, p, None{}))

def get(+ws: Facts(), +ks: Facts(), +b: U32, +p: Spot, +rel: U32, +bs: Mm.Buffers, +y: U32, +f: Far(128n, 0, rel), +t: Table(ks, rel, bs), h: {Get(ws, ks, b, p) == Some{y} : MU()}) -> {St.Get(To(ws, rel), bs, b, Spot.num(p, rel)) == Some{y} : MU()}:
  look(ws, b, p, rel, bs, y, Look(ks, b, p, None{}), f, h, g => table(ks, b, p, rel, bs, y, f, t, g))

# Expressions
# -----------

def Num.of(e: Sh.Exp) -> MU():
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case _:
      None{}

def Var.of(e: Sh.Exp) -> MU():
  match e:
    case Sh.Exp.var{i}:
      Some{i}
    case _:
      None{}

def Bin.adds(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case _:
      False{}

def Link.sum(o: Bool, r: MU(), k: MU()) -> MU():
  match o r k:
    case True{} Some{r0} Some{j}:
      Bool.pick(MU(), U32.is_eq(r0, G.Rel()), Some{j}, None{})
    case _ _ _:
      None{}

# the number of the word behind the machine that e is the place of
def Link.of(e: Sh.Exp) -> MU():
  match e:
    case Sh.Exp.op{o, x, y}:
      Link.sum(Bin.adds(o), Var.of(x), Num.of(y))
    case _:
      None{}

def Spot.or(l: MU(), v: MU()) -> Maybe<&2, Spot>:
  match l v:
    case Some{j} _:
      Some{Spot.link{j}}
    case None{} Some{x}:
      Some{Spot.at{x}}
    case None{} None{}:
      None{}

def E(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +ks: Facts()) -> MU():
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{+i}:
      L.Look(us, vs, i)
    case Sh.Exp.at{+b, +i}:
      Maybe.bind(&2, Spot, U32, Spot.or(Link.of(i), E(i, n, us, vs, ws, ks)), +p => Get(ws, ks, b, p))
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, U32, U32, E(x, n, us, vs, ws, ks), +a => Maybe.bind(&2, U32, U32, E(y, n, us, vs, ws, ks), b => Me.Bin.eval(o, a, b)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, U32, U32, E(x, n, us, vs, ws, ks), a => Some{Me.Ones(a)})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, U32, U32, E(c, n, us, vs, ws, ks), +a => Maybe.bind(&2, U32, U32, E(x, n, us, vs, ws, ks), +b => Maybe.bind(&2, U32, U32, E(y, n, us, vs, ws, ks), d => Some{Me.Pick(a, b, d)})))
    case Sh.Exp.lane{}:
      Some{n}

def bind.out(-A: Data, -B: Data, -G: Type, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -y: B, h: {Maybe.bind(&2, A, B, m, f) == Some{y} : Maybe<&2, B>}, next: @+x: A -> {m == Some{x} : Maybe<&2, A>} -> {f(x) == Some{y} : Maybe<&2, B>} -> G) -> G:
  match m:
    case None{}:
      K.none.some(B, G, y, h)
    case Some{+x}:
      next(x)({==})(h)

def bind.in(-A: Data, -B: Data, -m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -x: A, -y: B, h: {m == Some{x} : Maybe<&2, A>}, g: {f(x) == Some{y} : Maybe<&2, B>}) -> {Maybe.bind(&2, A, B, m, f) == Some{y} : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, A>, m, Some{x}, h) : {Maybe.bind(&2, A, B, _, f) == Some{y} : Maybe<&2, B>}
  g

def Ev(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers) -> MU():
  Ro.Ev(e, n, us, vs, To(ws, rel), bs)

def link.rel(b: Bool, +r: U32, +j: U32, +i: U32, +rel: U32, +us: L.Sets(), +vs: List<&2, U32>, e: {U32.is_eq(r, G.Rel()) == b : Bool}, h: {Bool.pick(MU(), b, Some{j}, None{}) == Some{i} : MU()}, +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}) ->
  {Maybe.bind(&2, U32, U32, L.Look(us, vs, r), a => Some{U32.add(a, j)}) == Some{U32.add(rel, i)} : MU()}:
  match b:
    case True{}:
      %K.some.inj(U32, j, i, h) : {Maybe.bind(&2, U32, U32, L.Look(us, vs, r), a => Some{U32.add(a, j)}) == Some{U32.add(rel, _)} : MU()}
      %Equal.sym(U32, r, G.Rel(), No.eq.of(r, G.Rel(), e)) : {Maybe.bind(&2, U32, U32, L.Look(us, vs, _), a => Some{U32.add(a, j)}) == Some{U32.add(rel, j)} : MU()}
      %Equal.sym(MU(), L.Look(us, vs, G.Rel()), Some{rel}, g) : {Maybe.bind(&2, U32, U32, _, a => Some{U32.add(a, j)}) == Some{U32.add(rel, j)} : MU()}
      {==}
    case False{}:
      K.none.some(U32, {Maybe.bind(&2, U32, U32, L.Look(us, vs, r), a => Some{U32.add(a, j)}) == Some{U32.add(rel, i)} : MU()}, i, h)

def link.y(y: Sh.Exp, +r: U32, +i: U32, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers, h: {Link.sum(True{}, Some{r}, Num.of(y)) == Some{i} : MU()}, +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}) ->
  {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}:
  match y:
    case Sh.Exp.k{+x0}:
      link.rel(U32.is_eq(r, G.Rel()), r, x0, i, rel, us, vs, {==}, h, g)
    case Sh.Exp.var{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, Sh.Exp.var{x0}}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.at{+x0, +x1}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, Sh.Exp.at{x0, x1}}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.op{+x0, +x1, +x2}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, Sh.Exp.op{x0, x1, x2}}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.ones{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, Sh.Exp.ones{x0}}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.pick{+x0, +x1, +x2}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, Sh.Exp.pick{x0, x1, x2}}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.lane{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{r}, Sh.Exp.lane{}}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)

def link.x(x: Sh.Exp, +y: Sh.Exp, +i: U32, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers, h: {Link.sum(True{}, Var.of(x), Num.of(y)) == Some{i} : MU()}, +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}) ->
  {Ev(Sh.Exp.op{Sh.Bin.add{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}:
  match x:
    case Sh.Exp.k{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.k{x0}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.var{+x0}:
      link.y(y, x0, i, n, us, vs, ws, rel, bs, h, g)
    case Sh.Exp.at{+x0, +x1}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.at{x0, x1}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.op{+x0, +x1, +x2}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.op{x0, x1, x2}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.ones{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.ones{x0}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.pick{+x0, +x1, +x2}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.pick{x0, x1, x2}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.lane{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.lane{}, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)

def link.o(o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +i: U32, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers, h: {Link.sum(Bin.adds(o), Var.of(x), Num.of(y)) == Some{i} : MU()}, +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}) ->
  {Ev(Sh.Exp.op{o, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}:
  match o:
    case Sh.Bin.add{}:
      link.x(x, y, i, n, us, vs, ws, rel, bs, h, g)
    case Sh.Bin.sub{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.sub{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.mul{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.mul{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.div{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.div{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.mod{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.mod{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.and{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.and{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.or{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.or{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.xor{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.xor{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.shl{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.shl{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.shr{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.shr{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.eq{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.eq{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.ne{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.ne{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.lt{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.lt{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Bin.ge{}:
      K.none.some(U32, {Ev(Sh.Exp.op{Sh.Bin.ge{}, x, y}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)

# the place of a word behind the machine
def link(e: Sh.Exp, +i: U32, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers, h: {Link.of(e) == Some{i} : MU()}, +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}) -> {Ev(e, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}:
  match e:
    case Sh.Exp.k{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.k{x0}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.var{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.var{x0}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.at{+x0, +x1}:
      K.none.some(U32, {Ev(Sh.Exp.at{x0, x1}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.op{+x0, +x1, +x2}:
      link.o(x0, x1, x2, i, n, us, vs, ws, rel, bs, h, g)
    case Sh.Exp.ones{+x0}:
      K.none.some(U32, {Ev(Sh.Exp.ones{x0}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.pick{+x0, +x1, +x2}:
      K.none.some(U32, {Ev(Sh.Exp.pick{x0, x1, x2}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)
    case Sh.Exp.lane{}:
      K.none.some(U32, {Ev(Sh.Exp.lane{}, n, us, vs, ws, rel, bs) == Some{U32.add(rel, i)} : MU()}, i, h)

def spot.or(l: MU(), v: MU(), +e: Sh.Exp, +p: Spot, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers, el: {Link.of(e) == l : MU()}, h: {Spot.or(l, v) == Some{p} : Maybe<&2, Spot>}, +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()},
  next: @+x: U32 -> {v == Some{x} : MU()} -> {Ev(e, n, us, vs, ws, rel, bs) == Some{x} : MU()}) -> {Ev(e, n, us, vs, ws, rel, bs) == Some{Spot.num(p, rel)} : MU()}:
  match l v:
    case Some{+j} _:
      %K.some.inj(Spot, Spot.link{j}, p, h) : {Ev(e, n, us, vs, ws, rel, bs) == Some{Spot.num(_, rel)} : MU()}
      link(e, j, n, us, vs, ws, rel, bs, el, g)
    case None{} Some{+x}:
      %K.some.inj(Spot, Spot.at{x}, p, h) : {Ev(e, n, us, vs, ws, rel, bs) == Some{Spot.num(_, rel)} : MU()}
      next(x)({==})
    case None{} None{}:
      K.none.some(Spot, {Ev(e, n, us, vs, ws, rel, bs) == Some{Spot.num(p, rel)} : MU()}, p, h)

# LEMMA: what E says is the value of e
def ex(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +ks: Facts(), +rel: U32, +bs: Mm.Buffers, +y: U32, +f: Far(128n, 0, rel), +t: Table(ks, rel, bs), +g: {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, h: {E(e, n, us, vs, ws, ks) == Some{y} : MU()}) ->
  {Ev(e, n, us, vs, ws, rel, bs) == Some{y} : MU()}:
  match e:
    case Sh.Exp.k{+x}:
      h
    case Sh.Exp.var{+i}:
      h
    case Sh.Exp.at{+b, +i}:
      bind.out(Spot, U32, {Ev(Sh.Exp.at{b, i}, n, us, vs, ws, rel, bs) == Some{y} : MU()}, Spot.or(Link.of(i), E(i, n, us, vs, ws, ks)), p => Get(ws, ks, b, p), y, h, +p => a => c =>
        bind.in(U32, U32, Ev(i, n, us, vs, ws, rel, bs), j => St.Get(To(ws, rel), bs, b, j), Spot.num(p, rel), y,
          spot.or(Link.of(i), E(i, n, us, vs, ws, ks), i, p, n, us, vs, ws, rel, bs, {==}, a, g, +x => d => ex(i, n, us, vs, ws, ks, rel, bs, x, f, t, g, d)), get(ws, ks, b, p, rel, bs, y, f, t, c)))
    case Sh.Exp.op{+o, +a, +b}:
      bind.out(U32, U32, {Ev(Sh.Exp.op{o, a, b}, n, us, vs, ws, rel, bs) == Some{y} : MU()}, E(a, n, us, vs, ws, ks), +u => Maybe.bind(&2, U32, U32, E(b, n, us, vs, ws, ks), v => Me.Bin.eval(o, u, v)), y, h, +u => p => q =>
        bind.in(U32, U32, Ev(a, n, us, vs, ws, rel, bs), +u => Maybe.bind(&2, U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Me.Bin.eval(o, u, v)), u, y, ex(a, n, us, vs, ws, ks, rel, bs, u, f, t, g, p),
          bind.out(U32, U32, {Maybe.bind(&2, U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Me.Bin.eval(o, u, v)) == Some{y} : MU()}, E(b, n, us, vs, ws, ks), v => Me.Bin.eval(o, u, v), y, q, +v => r => s =>
            bind.in(U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Me.Bin.eval(o, u, v), v, y, ex(b, n, us, vs, ws, ks, rel, bs, v, f, t, g, r), s))))
    case Sh.Exp.ones{+a}:
      bind.out(U32, U32, {Ev(Sh.Exp.ones{a}, n, us, vs, ws, rel, bs) == Some{y} : MU()}, E(a, n, us, vs, ws, ks), u => Some{Me.Ones(u)}, y, h, +u => p => q =>
        bind.in(U32, U32, Ev(a, n, us, vs, ws, rel, bs), u => Some{Me.Ones(u)}, u, y, ex(a, n, us, vs, ws, ks, rel, bs, u, f, t, g, p), q))
    case Sh.Exp.pick{+c, +a, +b}:
      bind.out(U32, U32, {Ev(Sh.Exp.pick{c, a, b}, n, us, vs, ws, rel, bs) == Some{y} : MU()}, E(c, n, us, vs, ws, ks), +w => Maybe.bind(&2, U32, U32, E(a, n, us, vs, ws, ks), +u => Maybe.bind(&2, U32, U32, E(b, n, us, vs, ws, ks), v => Some{Me.Pick(w, u, v)})), y, h, +w => p => q =>
        bind.in(U32, U32, Ev(c, n, us, vs, ws, rel, bs), +w => Maybe.bind(&2, U32, U32, Ev(a, n, us, vs, ws, rel, bs), +u => Maybe.bind(&2, U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Some{Me.Pick(w, u, v)})), w, y, ex(c, n, us, vs, ws, ks, rel, bs, w, f, t, g, p),
          bind.out(U32, U32, {Maybe.bind(&2, U32, U32, Ev(a, n, us, vs, ws, rel, bs), +u => Maybe.bind(&2, U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Some{Me.Pick(w, u, v)})) == Some{y} : MU()}, E(a, n, us, vs, ws, ks), +u => Maybe.bind(&2, U32, U32, E(b, n, us, vs, ws, ks), v => Some{Me.Pick(w, u, v)}), y, q, +u => r => s =>
            bind.in(U32, U32, Ev(a, n, us, vs, ws, rel, bs), +u => Maybe.bind(&2, U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Some{Me.Pick(w, u, v)}), u, y, ex(a, n, us, vs, ws, ks, rel, bs, u, f, t, g, r),
              bind.out(U32, U32, {Maybe.bind(&2, U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Some{Me.Pick(w, u, v)}) == Some{y} : MU()}, E(b, n, us, vs, ws, ks), v => Some{Me.Pick(w, u, v)}, y, s, +v => i => j =>
                bind.in(U32, U32, Ev(b, n, us, vs, ws, rel, bs), v => Some{Me.Pick(w, u, v)}, v, y, ex(b, n, us, vs, ws, ks, rel, bs, v, f, t, g, i), j))))))
    case Sh.Exp.lane{}:
      h

# Codes
# -----

# what is known: the variables us over those of the start, and the writes ws over the buffers of the start
type Env is Data:
  Env{us: L.Sets(), ws: Facts()}

def ME() -> Data:
  Maybe<&2, Env>

def Env.us(e: Env) -> L.Sets():
  match e:
    case Env{us, _}:
      us

def Env.ws(e: Env) -> Facts():
  match e:
    case Env{_, ws}:
      ws

def State(e: Env, +vs: List<&2, U32>, +rel: U32, +bs: Mm.Buffers) -> Me.St:
  match e:
    case Env{us, ws}:
      Me.St{L.Puts(us, vs), St.After(To(ws, rel), bs)}

def Then(m: ME(), f: L.Sets() -> Facts() -> ME()) -> ME():
  match m:
    case None{}:
      None{}
    case Some{Env{us, ws}}:
      f(us)(ws)

def Row(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +ks: Facts()) -> ME():
  match c:
    case Sh.Code.end{}:
      Some{Env{us, ws}}
    case Sh.Code.set{+i, e, +d}:
      Maybe.bind(&2, U32, Env, E(e, n, us, vs, ws, ks), x => Row(d, n, Con{L.Known{i, x}, us}, vs, ws, ks))
    case Sh.Code.put{+b, +a, +e, +d}:
      Maybe.bind(&2, Spot, Env, Spot.or(Link.of(a), E(a, n, us, vs, ws, ks)), +p => Maybe.bind(&2, U32, Env, E(e, n, us, vs, ws, ks), x => Row(d, n, us, vs, Con{Fact{b, p, x}, ws}, ks)))
    case Sh.Code.if{t, +a, +b, +d}:
      Maybe.bind(&2, U32, Env, E(t, n, us, vs, ws, ks), x => Then(Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks)))
    case Sh.Code.switch{_, _, _}:
      None{}
    case Sh.Code.case{_, _}:
      None{}

# each variable that c sets is one, and it is not the one that says where the words behind the machine are
def Row.ok(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, d}:
      Bool.and(Bool.and(L.Ok(i), Bool.not(U32.is_eq(i, G.Rel()))), Row.ok(d))
    case Sh.Code.put{_, _, _, d}:
      Row.ok(d)
    case Sh.Code.if{_, a, b, d}:
      Bool.and(Row.ok(a), Bool.and(Row.ok(b), Row.ok(d)))
    case _:
      False{}

def then.out(-G: Type, m: ME(), -f: L.Sets() -> Facts() -> ME(), -e: Env, h: {Then(m, f) == Some{e} : ME()}, next: @+us: L.Sets() -> @+ws: Facts() -> {m == Some{Env{us, ws}} : ME()} -> {f(us)(ws) == Some{e} : ME()} -> G) -> G:
  match m:
    case None{}:
      K.none.some(Env, G, e, h)
    case Some{Env{+us, +ws}}:
      next(us)(ws)({==})(h)

# one of the two answers
def pick.out(-G: Type, q: Bool, -a: ME(), -b: ME(), -e: Env, h: {Bool.pick(ME(), q, a, b) == Some{e} : ME()}, yes: {a == Some{e} : ME()} -> G, no: {b == Some{e} : ME()} -> G) -> G:
  match q:
    case True{}:
      yes(h)
    case False{}:
      no(h)

# what stays known of the variables
def Fine(+us: L.Sets(), +vs: List<&2, U32>, +rel: U32) -> Data:
  K.P2(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()})

def fine.set(+i: U32, +x: U32, +us: L.Sets(), +vs: List<&2, U32>, +rel: U32, h: Fine(us, vs, rel), +o: L.Yes(Bool.and(L.Ok(i), Bool.not(U32.is_eq(i, G.Rel()))))) -> Fine(Con{L.Known{i, x}, us}, vs, rel):
  (a, b) = h
  (K.and.i(L.Ok(i), L.Sets.ok(us), K.and.l(L.Ok(i), Bool.not(U32.is_eq(i, G.Rel())), o), a),
    (%Equal.sym(Bool, U32.is_eq(i, G.Rel()), False{}, St.not.false(U32.is_eq(i, G.Rel()), K.and.r(L.Ok(i), Bool.not(U32.is_eq(i, G.Rel())), o))) : {Bool.pick(MU(), _, Some{x}, L.Look(us, vs, G.Rel())) == Some{rel} : MU()}; b))

def fine(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +ks: Facts(), +rel: U32, +e: Env, +o: L.Yes(Row.ok(c)), +g: Fine(us, vs, rel), h: {Row(c, n, us, vs, ws, ks) == Some{e} : ME()}) -> Fine(Env.us(e), vs, rel):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Env, Env{us, ws}, e, h) : Fine(Env.us(_), vs, rel)
      g
    case Sh.Code.set{+i, +x, +d}:
      +q = Bool.and(L.Ok(i), Bool.not(U32.is_eq(i, G.Rel())))
      bind.out(U32, Env, Fine(Env.us(e), vs, rel), E(x, n, us, vs, ws, ks), y => Row(d, n, Con{L.Known{i, y}, us}, vs, ws, ks), e, h, +y => _ => k => fine(d, n, Con{L.Known{i, y}, us}, vs, ws, ks, rel, e, K.and.r(q, Row.ok(d), o), fine.set(i, y, us, vs, rel, g, K.and.l(q, Row.ok(d), o)), k))
    case Sh.Code.put{+b, +a, +x, +d}:
      bind.out(Spot, Env, Fine(Env.us(e), vs, rel), Spot.or(Link.of(a), E(a, n, us, vs, ws, ks)), +p => Maybe.bind(&2, U32, Env, E(x, n, us, vs, ws, ks), y => Row(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks)), e, h, +p => _ => k =>
        bind.out(U32, Env, Fine(Env.us(e), vs, rel), E(x, n, us, vs, ws, ks), y => Row(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks), e, k, +y => _ => l => fine(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks, rel, e, o, g, l)))
    case Sh.Code.if{+t, +a, +b, +d}:
      +oa = K.and.l(Row.ok(a), Bool.and(Row.ok(b), Row.ok(d)), o)
      +or = K.and.r(Row.ok(a), Bool.and(Row.ok(b), Row.ok(d)), o)
      bind.out(U32, Env, Fine(Env.us(e), vs, rel), E(t, n, us, vs, ws, ks), x => Then(Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks)), e, h, +x => _ => k =>
        then.out(Fine(Env.us(e), vs, rel), Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks), e, k, +us2 => +ws2 => p => l =>
          fine(d, n, us2, vs, ws2, ks, rel, e, K.and.r(Row.ok(b), Row.ok(d), or),
            pick.out(Fine(us2, vs, rel), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks), Env{us2, ws2}, p, q => fine(a, n, us, vs, ws, ks, rel, Env{us2, ws2}, oa, g, q), q => fine(b, n, us, vs, ws, ks, rel, Env{us2, ws2}, K.and.l(Row.ok(b), Row.ok(d), or), g, q)), l)))
    case Sh.Code.switch{+x, +a, +d}:
      K.none.some(Env, Fine(Env.us(e), vs, rel), e, h)
    case Sh.Code.case{+a, +d}:
      K.none.some(Env, Fine(Env.us(e), vs, rel), e, h)

def There(+ws: Facts(), +rel: U32, +bs: Mm.Buffers) -> Data:
  St.There(To(ws, rel), bs)

# when all places of the end are there, so are those before it
def there(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +ks: Facts(), +rel: U32, +bs: Mm.Buffers, +e: Env, +t: There(Env.ws(e), rel, bs), h: {Row(c, n, us, vs, ws, ks) == Some{e} : ME()}) -> There(ws, rel, bs):
  match c:
    case Sh.Code.end{}:
      %Equal.sym(Env, Env{us, ws}, e, K.some.inj(Env, Env{us, ws}, e, h)) : There(Env.ws(_), rel, bs)
      t
    case Sh.Code.set{+i, +x, +d}:
      bind.out(U32, Env, There(ws, rel, bs), E(x, n, us, vs, ws, ks), y => Row(d, n, Con{L.Known{i, y}, us}, vs, ws, ks), e, h, +y => _ => k => there(d, n, Con{L.Known{i, y}, us}, vs, ws, ks, rel, bs, e, t, k))
    case Sh.Code.put{+b, +a, +x, +d}:
      bind.out(Spot, Env, There(ws, rel, bs), Spot.or(Link.of(a), E(a, n, us, vs, ws, ks)), +p => Maybe.bind(&2, U32, Env, E(x, n, us, vs, ws, ks), y => Row(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks)), e, h, +p => _ => k =>
        bind.out(U32, Env, There(ws, rel, bs), E(x, n, us, vs, ws, ks), y => Row(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks), e, k, +y => _ => l => Ro.there.rest(b, Spot.num(p, rel), y, To(ws, rel), bs, there(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks, rel, bs, e, t, l))))
    case Sh.Code.if{+u, +a, +b, +d}:
      bind.out(U32, Env, There(ws, rel, bs), E(u, n, us, vs, ws, ks), x => Then(Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks)), e, h, +x => _ => k =>
        then.out(There(ws, rel, bs), Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks), e, k, +us2 => +ws2 => p => +l =>
          pick.out(There(ws, rel, bs), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks), Env{us2, ws2}, p, q => there(a, n, us, vs, ws, ks, rel, bs, Env{us2, ws2}, there(d, n, us2, vs, ws2, ks, rel, bs, e, t, l), q), q => there(b, n, us, vs, ws, ks, rel, bs, Env{us2, ws2}, there(d, n, us2, vs, ws2, ks, rel, bs, e, t, l), q))))
    case Sh.Code.switch{+x, +a, +d}:
      K.none.some(Env, There(ws, rel, bs), e, h)
    case Sh.Code.case{+a, +d}:
      K.none.some(Env, There(ws, rel, bs), e, h)

# THE LAW
# -------

def MS() -> Data:
  Maybe<&2, Me.St>

def Run(+c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +rel: U32, +bs: Mm.Buffers) -> MS():
  Me.Code.run(c, n, 0, 0, L.Puts(us, vs), St.After(To(ws, rel), bs))

def both.if(q: Bool, -a: ME(), -b: ME(), +A: MS(), +B: MS(), -e: Env, +s: Me.St, h: {Bool.pick(ME(), q, a, b) == Some{e} : ME()}, yes: {a == Some{e} : ME()} -> {A == Some{s} : MS()}, no: {b == Some{e} : ME()} -> {B == Some{s} : MS()}) ->
  {Bool.pick(MS(), q, A, B) == Some{s} : MS()}:
  match q:
    case True{}:
      yes(h)
    case False{}:
      no(h)

def then.in(+m: MS(), +d: Sh.Code, +n: U32, +us: List<&2, U32>, +cs: Mm.Buffers, +s: Me.St, h: {m == Some{Me.St{us, cs}} : MS()}, g: {Me.Code.run(d, n, 0, 0, us, cs) == Some{s} : MS()}) -> {Me.St.then(m, xs => ds => Me.Code.run(d, n, 0, 0, xs, ds)) == Some{s} : MS()}:
  %Equal.sym(MS(), m, Some{Me.St{us, cs}}, h) : {Me.St.then(_, xs => ds => Me.Code.run(d, n, 0, 0, xs, ds)) == Some{s} : MS()}
  g

# LAW: the run of a code is what Row computes, when the places that it writes are there. rel: where the words behind the machine start; ks: words of the buffers before it
def run(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +ws: Facts(), +ks: Facts(), +rel: U32, +bs: Mm.Buffers, +e: Env, +r: L.Room(vs), +f: Far(128n, 0, rel), +k: Table(ks, rel, bs), +g: Fine(us, vs, rel), +o: L.Yes(Row.ok(c)), +t: There(Env.ws(e), rel, bs), +h: {Row(c, n, us, vs, ws, ks) == Some{e} : ME()}) ->
  {Run(c, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}:
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Env, Env{us, ws}, e, h) : {Some{Me.St{L.Puts(us, vs), St.After(To(ws, rel), bs)}} == Some{State(_, vs, rel, bs)} : MS()}
      {==}
    case Sh.Code.set{+i, +x, +d}:
      +q = Bool.and(L.Ok(i), Bool.not(U32.is_eq(i, G.Rel())))
      bind.out(U32, Env, {Run(Sh.Code.set{i, x, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, E(x, n, us, vs, ws, ks), y => Row(d, n, Con{L.Known{i, y}, us}, vs, ws, ks), e, h, +y => v => +l =>
        Equal.trans(MS(), Run(Sh.Code.set{i, x, d}, n, us, vs, ws, rel, bs), Run(d, n, Con{L.Known{i, y}, us}, vs, ws, rel, bs), Some{State(e, vs, rel, bs)},
          Ro.set(i, x, d, n, us, vs, To(ws, rel), bs, y, r, K.p2.fst(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, g), there(d, n, Con{L.Known{i, y}, us}, vs, ws, ks, rel, bs, e, t, l), ex(x, n, us, vs, ws, ks, rel, bs, y, f, k, K.p2.snd(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, g), v)),
          run(d, n, Con{L.Known{i, y}, us}, vs, ws, ks, rel, bs, e, r, f, k, fine.set(i, y, us, vs, rel, g, K.and.l(q, Row.ok(d), o)), K.and.r(q, Row.ok(d), o), t, l)))
    case Sh.Code.put{+b, +a, +x, +d}:
      +gl = K.p2.snd(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, g)
      bind.out(Spot, Env, {Run(Sh.Code.put{b, a, x, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, Spot.or(Link.of(a), E(a, n, us, vs, ws, ks)), +p => Maybe.bind(&2, U32, Env, E(x, n, us, vs, ws, ks), y => Row(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks)), e, h, +p => v => l =>
        bind.out(U32, Env, {Run(Sh.Code.put{b, a, x, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, E(x, n, us, vs, ws, ks), y => Row(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks), e, l, +y => w => +m =>
          Equal.trans(MS(), Run(Sh.Code.put{b, a, x, d}, n, us, vs, ws, rel, bs), Run(d, n, us, vs, Con{Fact{b, p, y}, ws}, rel, bs), Some{State(e, vs, rel, bs)},
            Ro.put(b, a, x, d, n, us, vs, To(ws, rel), bs, Spot.num(p, rel), y, r, K.p2.fst(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, g), Ro.there.rest(b, Spot.num(p, rel), y, To(ws, rel), bs, there(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks, rel, bs, e, t, m)),
              spot.or(Link.of(a), E(a, n, us, vs, ws, ks), a, p, n, us, vs, ws, rel, bs, {==}, v, gl, +z => j => ex(a, n, us, vs, ws, ks, rel, bs, z, f, k, gl, j)), ex(x, n, us, vs, ws, ks, rel, bs, y, f, k, gl, w),
              Ro.there.first(b, Spot.num(p, rel), y, To(ws, rel), bs, there(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks, rel, bs, e, t, m))),
            run(d, n, us, vs, Con{Fact{b, p, y}, ws}, ks, rel, bs, e, r, f, k, g, o, t, m))))
    case Sh.Code.if{+u, +a, +b, +d}:
      +oa = K.and.l(Row.ok(a), Bool.and(Row.ok(b), Row.ok(d)), o)
      +or = K.and.r(Row.ok(a), Bool.and(Row.ok(b), Row.ok(d)), o)
      +ob = K.and.l(Row.ok(b), Row.ok(d), or)
      bind.out(U32, Env, {Run(Sh.Code.if{u, a, b, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, E(u, n, us, vs, ws, ks), x => Then(Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks)), e, h, +x => v => l =>
        then.out({Run(Sh.Code.if{u, a, b, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, Bool.pick(ME(), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks)), +us2 => +ws2 => Row(d, n, us2, vs, ws2, ks), e, l, +us2 => +ws2 => +p => +m =>
          Equal.trans(MS(), Run(Sh.Code.if{u, a, b, d}, n, us, vs, ws, rel, bs), Me.St.then(Bool.pick(MS(), U32.is_ne(x, 0), Run(a, n, us, vs, ws, rel, bs), Run(b, n, us, vs, ws, rel, bs)), xs => ds => Me.Code.run(d, n, 0, 0, xs, ds)), Some{State(e, vs, rel, bs)},
            Ro.ask(U32.is_ne(x, 0), u, a, b, d, n, us, vs, To(ws, rel), bs, x, r, K.p2.fst(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, g), there(Sh.Code.if{u, a, b, d}, n, us, vs, ws, ks, rel, bs, e, t, h),
              ex(u, n, us, vs, ws, ks, rel, bs, x, f, k, K.p2.snd(L.Yes(L.Sets.ok(us)), {L.Look(us, vs, G.Rel()) == Some{rel} : MU()}, g), v), {==}),
            then.in(Bool.pick(MS(), U32.is_ne(x, 0), Run(a, n, us, vs, ws, rel, bs), Run(b, n, us, vs, ws, rel, bs)), d, n, L.Puts(us2, vs), St.After(To(ws2, rel), bs), State(e, vs, rel, bs),
              both.if(U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks), Run(a, n, us, vs, ws, rel, bs), Run(b, n, us, vs, ws, rel, bs), Env{us2, ws2}, Me.St{L.Puts(us2, vs), St.After(To(ws2, rel), bs)}, p,
                q => run(a, n, us, vs, ws, ks, rel, bs, Env{us2, ws2}, r, f, k, g, oa, there(d, n, us2, vs, ws2, ks, rel, bs, e, t, m), q), q => run(b, n, us, vs, ws, ks, rel, bs, Env{us2, ws2}, r, f, k, g, ob, there(d, n, us2, vs, ws2, ks, rel, bs, e, t, m), q)),
              run(d, n, us2, vs, ws2, ks, rel, bs, e, r, f, k,
                pick.out(Fine(us2, vs, rel), U32.is_ne(x, 0), Row(a, n, us, vs, ws, ks), Row(b, n, us, vs, ws, ks), Env{us2, ws2}, p, q => fine(a, n, us, vs, ws, ks, rel, Env{us2, ws2}, oa, g, q), q => fine(b, n, us, vs, ws, ks, rel, Env{us2, ws2}, ob, g, q)), K.and.r(Row.ok(b), Row.ok(d), or), t, m)))))
    case Sh.Code.switch{+x, +a, +d}:
      K.none.some(Env, {Run(Sh.Code.switch{x, a, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, e, h)
    case Sh.Code.case{+a, +d}:
      K.none.some(Env, {Run(Sh.Code.case{a, d}, n, us, vs, ws, rel, bs) == Some{State(e, vs, rel, bs)} : MS()}, e, h)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./writes.bend as Wr
import ./lets.bend as L
import ./marks.bend as M
import ./rooms.bend as Ro
import ./cells.bend as C
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./together.bend as T
import ./zones.bend as Zo
import ./width_touched.bend as Wi

# What a code on areas touches
# ============================
#
# R.go of ./areas_run.bend says how a code ends that computes on known words of areas. This file says which words it touches: `Sites` finds them from the text of the code, in the same way as R.Go finds the end. So each code
# that R.go is used for has its touches for no more work, and M.Apart.law of ../../Build/proofs/lanes_main.bend needs them.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Xs() -> Data:
  List<&2, U32>

def Zs() -> Data:
  Zo.Zones()

def Val() -> Data:
  Maybe<&2, A.Val>

def End() -> Data:
  Maybe<&2, R.State>

# a word of an area; w: whether the code writes it
type Site is Data:
  Site{w: Bool, p: V.Spot}

def Places() -> Data:
  List<&2, Site>

def And(xs: Places(), ys: Places()) -> Places():
  List.append(&2, Site, xs, ys)

def Of(w: Bool, m: Maybe<&2, V.Spot>) -> Places():
  match m:
    case None{}:
      Nil{}
    case Some{p}:
      [Site{w, p}]

# what the expression e reads
def Reads(e: Sh.Exp, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas()) -> Places():
  match e:
    case Sh.Exp.at{+b, +i}:
      And(Reads(i, us, fs, ps, rs), Of(False{}, Maybe.bind(&2, A.Val, V.Spot, V.Sx(i, us, fs, ps, rs), v => V.Place(v, b, rs))))
    case Sh.Exp.op{_, +x, +y}:
      And(Reads(x, us, fs, ps, rs), Reads(y, us, fs, ps, rs))
    case Sh.Exp.ones{+x}:
      Reads(x, us, fs, ps, rs)
    case Sh.Exp.pick{+c, +x, +y}:
      And(Reads(c, us, fs, ps, rs), And(Reads(x, us, fs, ps, rs), Reads(y, us, fs, ps, rs)))
    case _:
      Nil{}

# what comes after a value, when there is one
def Then(-X: Data, m: Maybe<&2, X>, f: X -> Places()) -> Places():
  match m:
    case None{}:
      Nil{}
    case Some{x}:
      f(x)

# what the code c touches, as R.Go
def Sites(c: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas()) -> Places():
  match c:
    case Sh.Code.end{}:
      Nil{}
    case Sh.Code.set{+i, +e, +d}:
      And(Reads(e, us, fs, ps, rs), Then(A.Val, V.Sx(e, us, fs, ps, rs), v => Sites(d, Con{V.Fact{i, v}, us}, fs, ps, rs)))
    case Sh.Code.put{+u, +a, +e, +d}:
      And(Reads(a, us, fs, ps, rs), And(Reads(e, us, fs, ps, rs), Then(A.Val, V.Sx(a, us, fs, ps, rs), +w => Then(V.Spot, V.Place(w, u, rs), +p => Con{Site{True{}, p}, Then(A.Val, V.Sx(e, us, fs, ps, rs), v => Sites(d, us, fs, R.Upd.at(p, ps, v), rs))}))))
    case Sh.Code.if{+t, +a, +b, +d}:
      And(Reads(t, us, fs, ps, rs), Then(A.Val, V.Sx(t, us, fs, ps, rs), +v => And(Bool.pick(Places(), U32.is_ne(A.Real(v, rs), 0), Sites(a, us, fs, ps, rs), Sites(b, us, fs, ps, rs)),
        Then(R.State, Bool.pick(End(), U32.is_ne(A.Real(v, rs), 0), R.Go(a, us, fs, ps, rs), R.Go(b, us, fs, ps, rs)), +y => Sites(d, R.State.us(y), fs, R.State.ps(y), rs)))))
    case _:
      Nil{}

# the lane may touch the word of this place. s: where its slice starts
def May(+x: Site, +rs: A.Areas(), +s: U32, +zs: Zs()) -> Data:
  match x:
    case Site{+w, V.Spot{+r, +q}}:
      Yes(Zo.Zones.have(zs, T.Touch{w, A.Buf(rs, r), A.Addr(rs, s, r, q)}))

def All(xs: Places(), +rs: A.Areas(), +s: U32, +zs: Zs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(May(x, rs, s, zs), All(rest, rs, s, zs))

# Its proof
# ---------

def all.l(xs: Places(), +ys: Places(), +rs: A.Areas(), +s: U32, +zs: Zs(), h: All(And(xs, ys), rs, s, zs)) -> All(xs, rs, s, zs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, t}:
      (a, all.l(rest, ys, rs, s, zs, t))

def all.r(xs: Places(), +ys: Places(), +rs: A.Areas(), +s: U32, +zs: Zs(), h: All(And(xs, ys), rs, s, zs)) -> All(ys, rs, s, zs):
  match xs h:
    case Nil{} g:
      g
    case Con{+x, +rest} Tuple{_, t}:
      all.r(rest, ys, rs, s, zs, t)

def Now(+e: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas()) -> T.Touches():
  T.Exp.touches(M.X(e), n, L.Puts(V.Un(us, rs), vs), bs)

# the index of the slice reads nothing of its own
def index.in(c: Bool, +e: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +zs: Zs(), h: Zo.Inside(T.Exp.touches(e, n, ws, bs), zs)) -> Zo.Inside(T.Exp.touches(G.Group.index(Bool.pick(U32, c, 0, 1), e), n, ws, bs), zs):
  match c:
    case True{}:
      h
    case False{}:
      h

# the place of a value
def of.place(+w: Bool, +b: U32, +x: A.Val, +p: V.Spot, +m: Val(), +rs: A.Areas(), +s: U32, +zs: Zs(), em: {m == Some{x} : Val()}, ep: {V.Place(x, b, rs) == Some{p} : Maybe<&2, V.Spot>}, h: All(Of(w, Maybe.bind(&2, A.Val, V.Spot, m, v => V.Place(v, b, rs))), rs, s, zs)) -> All(Of(w, Some{p}), rs, s, zs):
  %ep : All(Of(w, _), rs, s, zs)
  %em : All(Of(w, Maybe.bind(&2, A.Val, V.Spot, _, v => V.Place(v, b, rs))), rs, s, zs)
  h

def at.spot(p: V.Spot, +b: U32, +i: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), ai: V.Aimed(b, V.At(b, i, n, ws, bs), rs, s, p), h: All(Of(False{}, Some{p}), rs, s, zs), g: Zo.Inside(T.Exp.touches(M.X(i), n, ws, bs), zs)) ->
    Zo.Inside(T.Exp.touches(M.X(Sh.Exp.at{b, i}), n, ws, bs), zs):
  match p ai h:
    case V.Spot{+r, +q} Tuple{+be, Tuple{_, +ix}} Tuple{o, _}:
      %Equal.sym(Maybe<&2, U32>, V.At(b, i, n, ws, bs), Some{A.Addr(rs, s, r, q)}, ix) : Zo.Inside(T.Both(T.Exp.touches(G.Group.index(b, M.X(i)), n, ws, bs), T.Next(_, j => [T.Touch{False{}, b, j}])), zs)
      %Equal.sym(U32, b, A.Buf(rs, r), be) : Zo.Inside(T.Both(T.Exp.touches(G.Group.index(_, M.X(i)), n, ws, bs), [T.Touch{False{}, _, A.Addr(rs, s, r, q)}]), zs)
      Wi.both(T.Exp.touches(G.Group.index(A.Buf(rs, r), M.X(i)), n, ws, bs), [T.Touch{False{}, A.Buf(rs, r), A.Addr(rs, s, r, q)}], zs, index.in(A.Area.c(A.Nth(rs, r)), M.X(i), n, ws, bs, zs, g), (o, Unit{}))

def at.place(+b: U32, +i: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +w: A.Val, +hw: {V.Sx(i, us, fs, ps, rs) == Some{w} : Val()}, +v: A.Val,
  t: Sigma<V.Spot, p => {V.Place(w, b, rs) == Some{p} : Maybe<&2, V.Spot>} & {V.Got(ps, p) == Some{v} : Val()}>, h: All(Of(False{}, Maybe.bind(&2, A.Val, V.Spot, V.Sx(i, us, fs, ps, rs), x => V.Place(x, b, rs))), rs, s, zs), g: Zo.Inside(Now(i, n, us, vs, bs, rs), zs)) -> Zo.Inside(Now(Sh.Exp.at{b, i}, n, us, vs, bs, rs), zs):
  match t:
    case (+p, (+ep, _)):
      at.spot(p, b, i, n, L.Puts(V.Un(us, rs), vs), bs, rs, s, zs, V.at.place(p, b, i, n, L.Puts(V.Un(us, rs), vs), bs, rs, s, w, R.base(us, vs, fs, ps, bs, rs, s, r, su), R.value(i, n, us, vs, fs, ps, bs, rs, s, w, r, fi, su, hw), V.place(w, b, rs, s, p, ep)),
        of.place(False{}, b, w, p, V.Sx(i, us, fs, ps, rs), rs, s, zs, hw, ep, h), g)

# what holds of an expression that has a value
def Fine(+e: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs()) -> Type:
  @+v: A.Val -> {V.Sx(e, us, fs, ps, rs) == Some{v} : Val()} -> Zo.Inside(Now(e, n, us, vs, bs, rs), zs)

def at.value(+b: U32, +i: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +v: A.Val,
  t: Sigma<A.Val, w => {V.Sx(i, us, fs, ps, rs) == Some{w} : Val()} & {V.Load(b, w, ps, rs) == Some{v} : Val()}>, h: All(Of(False{}, Maybe.bind(&2, A.Val, V.Spot, V.Sx(i, us, fs, ps, rs), x => V.Place(x, b, rs))), rs, s, zs), next: Fine(i, n, us, vs, fs, ps, bs, rs, s, zs)) -> Zo.Inside(Now(Sh.Exp.at{b, i}, n, us, vs, bs, rs), zs):
  match t:
    case (+w, (+hw, f)):
      at.place(b, i, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, w, hw, v, Ro.bind.split(V.Spot, A.Val, V.Place(w, b, rs), p => V.Got(ps, p), v, f), h, next(w)(hw))

def two.right(+x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), -f: A.Val -> Val(), +v: A.Val, hx: Zo.Inside(Now(x, n, us, vs, bs, rs), zs),
  t: Sigma<A.Val, b => {V.Sx(y, us, fs, ps, rs) == Some{b} : Val()} & {f(b) == Some{v} : Val()}>, ny: Fine(y, n, us, vs, fs, ps, bs, rs, s, zs)) -> Zo.Inside(T.Both(Now(x, n, us, vs, bs, rs), Now(y, n, us, vs, bs, rs)), zs):
  match t:
    case (+b, (hb, _)):
      Wi.both(Now(x, n, us, vs, bs, rs), Now(y, n, us, vs, bs, rs), zs, hx, ny(b)(hb))

def two.in(+x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), -f: A.Val -> A.Val -> Val(), +v: A.Val,
  t: Sigma<A.Val, a => {V.Sx(x, us, fs, ps, rs) == Some{a} : Val()} & {Maybe.bind(&2, A.Val, A.Val, V.Sx(y, us, fs, ps, rs), f(a)) == Some{v} : Val()}>, nx: Fine(x, n, us, vs, fs, ps, bs, rs, s, zs), ny: Fine(y, n, us, vs, fs, ps, bs, rs, s, zs)) ->
    Zo.Inside(T.Both(Now(x, n, us, vs, bs, rs), Now(y, n, us, vs, bs, rs)), zs):
  match t:
    case (+a, (+ha, g)):
      two.right(x, y, n, us, vs, fs, ps, bs, rs, s, zs, f(a), v, nx(a)(ha), Ro.bind.split(A.Val, A.Val, V.Sx(y, us, fs, ps, rs), f(a), v, g), ny)

def some.in(+x: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), -f: A.Val -> Val(), +v: A.Val, t: Sigma<A.Val, a => {V.Sx(x, us, fs, ps, rs) == Some{a} : Val()} & {f(a) == Some{v} : Val()}>, nx: Fine(x, n, us, vs, fs, ps, bs, rs, s, zs)) -> Zo.Inside(Now(x, n, us, vs, bs, rs), zs):
  match t:
    case (+a, (ha, _)):
      nx(a)(ha)

def pick.in(+c: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), +v: A.Val,
  t: Sigma<A.Val, a => {V.Sx(c, us, fs, ps, rs) == Some{a} : Val()} & {Maybe.bind(&2, A.Val, A.Val, V.Sx(x, us, fs, ps, rs), +b => Maybe.bind(&2, A.Val, A.Val, V.Sx(y, us, fs, ps, rs), +d => Some{V.Picked(A.Real(a, rs), b, d)})) == Some{v} : Val()}>,
  nc: Fine(c, n, us, vs, fs, ps, bs, rs, s, zs), nx: Fine(x, n, us, vs, fs, ps, bs, rs, s, zs), ny: Fine(y, n, us, vs, fs, ps, bs, rs, s, zs)) -> Zo.Inside(Now(Sh.Exp.pick{c, x, y}, n, us, vs, bs, rs), zs):
  match t:
    case (+a, (ha, g)):
      Wi.both(Now(c, n, us, vs, bs, rs), T.Both(Now(x, n, us, vs, bs, rs), Now(y, n, us, vs, bs, rs)), zs, nc(a)(ha), two.in(x, y, n, us, vs, fs, ps, bs, rs, s, zs, +b => +d => Some{V.Picked(A.Real(a, rs), b, d)}, v,
        Ro.bind.split(A.Val, A.Val, V.Sx(x, us, fs, ps, rs), +b => Maybe.bind(&2, A.Val, A.Val, V.Sx(y, us, fs, ps, rs), +d => Some{V.Picked(A.Real(a, rs), b, d)}), v, g), nx, ny))

# LEMMA: an expression reads what Reads finds
def reads(e: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: All(Reads(e, us, fs, ps, rs), rs, s, zs), +v: A.Val, ev: {V.Sx(e, us, fs, ps, rs) == Some{v} : Val()}) ->
    Zo.Inside(Now(e, n, us, vs, bs, rs), zs):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{+b, +i}:
      +o = Of(False{}, Maybe.bind(&2, A.Val, V.Spot, V.Sx(i, us, fs, ps, rs), x => V.Place(x, b, rs)))
      +hi = {all.l(Reads(i, us, fs, ps, rs), o, rs, s, zs, h) : All(Reads(i, us, fs, ps, rs), rs, s, zs)}
      at.value(b, i, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, v, Ro.bind.split(A.Val, A.Val, V.Sx(i, us, fs, ps, rs), +w => V.Load(b, w, ps, rs), v, ev), all.r(Reads(i, us, fs, ps, rs), o, rs, s, zs, h), +w => g => reads(i, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, hi, w, g))
    case Sh.Exp.op{+o, +x, +y}:
      +hx = {all.l(Reads(x, us, fs, ps, rs), Reads(y, us, fs, ps, rs), rs, s, zs, h) : All(Reads(x, us, fs, ps, rs), rs, s, zs)}
      +hy = {all.r(Reads(x, us, fs, ps, rs), Reads(y, us, fs, ps, rs), rs, s, zs, h) : All(Reads(y, us, fs, ps, rs), rs, s, zs)}
      two.in(x, y, n, us, vs, fs, ps, bs, rs, s, zs, +a => +b => A.Op(C.Masked(y), o, a, b, rs), v, Ro.bind.split(A.Val, A.Val, V.Sx(x, us, fs, ps, rs), +a => Maybe.bind(&2, A.Val, A.Val, V.Sx(y, us, fs, ps, rs), +b => A.Op(C.Masked(y), o, a, b, rs)), v, ev),
        +w => g => reads(x, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, hx, w, g), +w => g => reads(y, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, hy, w, g))
    case Sh.Exp.ones{+x}:
      some.in(x, n, us, vs, fs, ps, bs, rs, s, zs, +a => Some{A.Num{Me.Ones(A.Real(a, rs))}}, v, Ro.bind.split(A.Val, A.Val, V.Sx(x, us, fs, ps, rs), +a => Some{A.Num{Me.Ones(A.Real(a, rs))}}, v, ev), +w => g => reads(x, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, h, w, g))
    case Sh.Exp.pick{+c, +x, +y}:
      +rc = Reads(c, us, fs, ps, rs)
      +rx = Reads(x, us, fs, ps, rs)
      +ry = Reads(y, us, fs, ps, rs)
      +hc = {all.l(rc, And(rx, ry), rs, s, zs, h) : All(rc, rs, s, zs)}
      +h2 = {all.r(rc, And(rx, ry), rs, s, zs, h) : All(And(rx, ry), rs, s, zs)}
      +hx = {all.l(rx, ry, rs, s, zs, h2) : All(rx, rs, s, zs)}
      +hy = {all.r(rx, ry, rs, s, zs, h2) : All(ry, rs, s, zs)}
      pick.in(c, x, y, n, us, vs, fs, ps, bs, rs, s, zs, v, Ro.bind.split(A.Val, A.Val, V.Sx(c, us, fs, ps, rs), +a => Maybe.bind(&2, A.Val, A.Val, V.Sx(x, us, fs, ps, rs), +b => Maybe.bind(&2, A.Val, A.Val, V.Sx(y, us, fs, ps, rs), +d => Some{V.Picked(A.Real(a, rs), b, d)})), v, ev),
        +w => g => reads(c, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, hc, w, g), +w => g => reads(x, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, hx, w, g), +w => g => reads(y, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, hy, w, g))

# A piece of code
# ---------------

def Touch(+c: Sh.Code, +n: U32, +ws: Xs(), +bs: Mm.Buffers) -> T.Touches():
  T.Code.touches(G.Group.slice(c), n, 0, 0, ws, bs)

# the code after this one, from any state. b and j: as in R.go
def Next(+d: Sh.Code, +n: U32, +vs: Xs(), +fs: V.Facts(), +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs()) -> Type:
  @+us: V.Facts() -> @+ps: V.Cells() -> @+bs: Mm.Buffers -> R.Sure(us, vs, fs, ps, bs, rs, s) -> R.Miss(ps, rs, s, b, j) -> {R.Go(d, us, fs, ps, rs) == Some{z} : End()} -> All(Sites(d, us, fs, ps, rs), rs, s, zs) -> Zo.Inside(Touch(d, n, L.Puts(V.Un(us, rs), vs), bs), zs)

def then.some(-X: Data, m: Maybe<&2, X>, +x: X, -f: X -> Places(), +rs: A.Areas(), +s: U32, +zs: Zs(), e: {m == Some{x} : Maybe<&2, X>}, h: All(Then(X, m, f), rs, s, zs)) -> All(f(x), rs, s, zs):
  %e : All(Then(X, _, f), rs, s, zs)
  h

# the expression e has the value v and reads what it may
def known(+e: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +v: A.Val, +ev: {V.Sx(e, us, fs, ps, rs) == Some{v} : Val()}, h: All(Reads(e, us, fs, ps, rs), rs, s, zs)) ->
    K.P2(A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs), Zo.Inside(Now(e, n, us, vs, bs, rs), zs)):
  (R.value(e, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, ev), reads(e, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, h, v, ev))

def set.in(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas(), +zs: Zs(), +v: A.Val, k: K.P2(A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs), Zo.Inside(Now(e, n, us, vs, bs, rs), zs)), h: Zo.Inside(Touch(d, n, L.Puts(V.Un(Con{V.Fact{i, v}, us}, rs), vs), bs), zs)) ->
    Zo.Inside(Touch(Sh.Code.set{i, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  (g, re) = k
  %Equal.sym(Maybe<&2, U32>, R.Num(e, n, us, vs, bs, rs), Some{A.Real(v, rs)}, g) : Zo.Inside(T.Both(Now(e, n, us, vs, bs, rs), T.Next(_, x => T.Code.touches(G.Group.slice(d), n, 0, 0, Me.With(U32, L.Puts(V.Un(us, rs), vs), i, 0, x), bs))), zs)
  Wi.both(Now(e, n, us, vs, bs, rs), Touch(d, n, L.Puts(V.Un(Con{V.Fact{i, v}, us}, rs), vs), bs), zs, re, h)

def set.go(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +m: {R.May(i) == True{} : Bool},
  t: Sigma<A.Val, v => {V.Sx(e, us, fs, ps, rs) == Some{v} : Val()} & {R.Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs) == Some{z} : End()}>, +a: All(Sites(Sh.Code.set{i, e, d}, us, fs, ps, rs), rs, s, zs), next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.set{i, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match t:
    case (+v, (+ev, h)):
      +t2 = Then(A.Val, V.Sx(e, us, fs, ps, rs), x => Sites(d, Con{V.Fact{i, x}, us}, fs, ps, rs))
      set.in(i, e, d, n, us, vs, bs, rs, zs, v, known(e, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, v, ev, all.l(Reads(e, us, fs, ps, rs), t2, rs, s, zs, a)),
        next(Con{V.Fact{i, v}, us})(ps)(bs)(R.sure.set(i, v, us, vs, fs, ps, bs, rs, s, m, su))(mi)(h)(then.some(A.Val, V.Sx(e, us, fs, ps, rs), v, x => Sites(d, Con{V.Fact{i, x}, us}, fs, ps, rs), rs, s, zs, ev, all.r(Reads(e, us, fs, ps, rs), t2, rs, s, zs, a))))

def set.if(q: Bool, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +m: {R.May(i) == q : Bool},
  h: {Bool.pick(End(), q, Maybe.bind(&2, A.Val, R.State, V.Sx(e, us, fs, ps, rs), v => R.Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs)), None{}) == Some{z} : End()}, +a: All(Sites(Sh.Code.set{i, e, d}, us, fs, ps, rs), rs, s, zs), next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.set{i, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match q:
    case True{}:
      set.go(i, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su, mi, m, Ro.bind.split(A.Val, R.State, V.Sx(e, us, fs, ps, rs), v => R.Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs), z, h), a, next)
    case False{}:
      K.none.some(R.State, Zo.Inside(Touch(Sh.Code.set{i, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs), z, h)

def put.next(+d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +ds: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), w: R.Wrote(bs, ds, us, vs, fs, ps, rs, s, b, j), h: {R.Go(d, us, fs, ps, rs) == Some{z} : End()}, m: All(Sites(d, us, fs, ps, rs), rs, s, zs),
  next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(d, n, L.Puts(V.Un(us, rs), vs), ds), zs):
  match w:
    case (su, (mi, _)):
      next(us)(ps)(ds)(su)(mi)(h)(m)

# the write itself
def put.in(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs(), +k: Nat, +i: U32, +v: A.Val, +be: {u == A.Buf(rs, k) : U32}, +ha: {V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs) == Some{A.Addr(rs, s, k, i)} : Maybe<&2, U32>},
  ke: K.P2(A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs), Zo.Inside(Now(e, n, us, vs, bs, rs), zs)), ra: Zo.Inside(Now(a, n, us, vs, bs, rs), zs), +w: R.Writes(bs, ds, rs, s, k, i, v), o: May(Site{True{}, V.Spot{k, i}}, rs, s, zs), h: Zo.Inside(Touch(d, n, L.Puts(V.Un(us, rs), vs), ds), zs)) ->
    Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  (g, re) = ke
  +ws = L.Puts(V.Un(us, rs), vs)
  +te = Now(e, n, us, vs, bs, rs)
  +ad = A.Addr(rs, s, k, i)
  %Equal.sym(Maybe<&2, U32>, V.At(u, a, n, ws, bs), Some{ad}, ha) :
    Zo.Inside(T.Both(T.Exp.touches(G.Group.index(u, M.X(a)), n, ws, bs), T.Both(te, T.Next(_, +q => Con{T.Touch{True{}, u, q}, T.Next(R.Num(e, n, us, vs, bs, rs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, u, q, x)), xs => cs => Touch(d, n, xs, cs)))}))), zs)
  %Equal.sym(Maybe<&2, U32>, R.Num(e, n, us, vs, bs, rs), Some{A.Real(v, rs)}, g) :
    Zo.Inside(T.Both(T.Exp.touches(G.Group.index(u, M.X(a)), n, ws, bs), T.Both(te, Con{T.Touch{True{}, u, ad}, T.Next(_, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, u, ad, x)), xs => cs => Touch(d, n, xs, cs)))})), zs)
  %Equal.sym(U32, u, A.Buf(rs, k), be) :
    Zo.Inside(T.Both(T.Exp.touches(G.Group.index(_, M.X(a)), n, ws, bs), T.Both(te, Con{T.Touch{True{}, _, ad}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, _, ad, A.Real(v, rs))), xs => cs => Touch(d, n, xs, cs))})), zs)
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, A.Buf(rs, k), ad, A.Real(v, rs)), Some{ds}, w) :
    Zo.Inside(T.Both(T.Exp.touches(G.Group.index(A.Buf(rs, k), M.X(a)), n, ws, bs), T.Both(te, Con{T.Touch{True{}, A.Buf(rs, k), ad}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, _), xs => cs => Touch(d, n, xs, cs))})), zs)
  +more = {Con{T.Touch{True{}, A.Buf(rs, k), ad}, Touch(d, n, ws, ds)} : T.Touches()}
  Wi.both(T.Exp.touches(G.Group.index(A.Buf(rs, k), M.X(a)), n, ws, bs), T.Both(te, more), zs, index.in(A.Area.c(A.Nth(rs, k)), M.X(a), n, ws, bs, zs, ra), Wi.both(te, more, zs, re, (o, h)))

def put.can(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +k: Nat, +i: U32, +y: A.Val, +v: A.Val, +be: {u == A.Buf(rs, k) : U32}, +hk: {A.Has(rs, k, i) == True{} : Bool},
  +ha: {V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs) == Some{A.Addr(rs, s, k, i)} : Maybe<&2, U32>}, +hf: {V.Find(ps, k, i) == Some{y} : Val()}, ke: K.P2(A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs), Zo.Inside(Now(e, n, us, vs, bs, rs), zs)), ra: Zo.Inside(Now(a, n, us, vs, bs, rs), zs), h: {R.Go(d, us, fs, V.Upd(ps, k, i, v), rs) == Some{z} : End()},
  o: May(Site{True{}, V.Spot{k, i}}, rs, s, zs), m: All(Sites(d, us, fs, V.Upd(ps, k, i, v), rs), rs, s, zs), ca: Wr.Can(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs)), next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match ca:
    case (+ds, +w):
      put.in(u, a, e, d, n, us, vs, bs, ds, rs, s, zs, k, i, v, be, ha, ke, ra, w, o, put.next(d, n, us, vs, fs, V.Upd(ps, k, i, v), bs, ds, z, rs, s, b, j, zs, R.wrote(k, i, y, v, us, vs, fs, ps, bs, ds, rs, s, b, j, fi, hk, su, mi, hf, w), h, m, next))

def put.spot(p: V.Spot, +u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +y: A.Val, +v: A.Val,
  ai: V.Aimed(u, V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs), rs, s, p), +hf: {V.Got(ps, p) == Some{y} : Val()}, ke: K.P2(A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs), Zo.Inside(Now(e, n, us, vs, bs, rs), zs)), ra: Zo.Inside(Now(a, n, us, vs, bs, rs), zs), h: {R.Go(d, us, fs, R.Upd.at(p, ps, v), rs) == Some{z} : End()},
  o: May(Site{True{}, p}, rs, s, zs), m: All(Sites(d, us, fs, R.Upd.at(p, ps, v), rs), rs, s, zs), next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match p ai:
    case V.Spot{+k, +i} Tuple{+be, Tuple{+hk, +ha}}:
      put.can(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, fi, su, mi, k, i, y, v, be, hk, ha, hf, ke, ra, h, o, m, R.can(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(y, rs), A.Real(v, rs), K.p2.fst({Me.Read(bs, A.Buf(rs, k), A.Addr(rs, s, k, i)) == Some{A.Real(y, rs)} : Maybe<&2, U32>}, {A.Has(rs, k, i) == True{} : Bool},
        V.find(ps, k, i, y, rs, s, bs, R.all.of(us, vs, fs, ps, bs, rs, s, su), hf))), next)

# what comes after the place, and after the value
def At.place(+e: Sh.Exp, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +p: V.Spot) -> Places():
  Con{Site{True{}, p}, Then(A.Val, V.Sx(e, us, fs, ps, rs), v => Sites(d, us, fs, R.Upd.at(p, ps, v), rs))}

def At.value(+u: U32, +e: Sh.Exp, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +w: A.Val) -> Places():
  Then(V.Spot, V.Place(w, u, rs), +p => At.place(e, d, us, fs, ps, rs, p))

def put.value(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +w: A.Val, +p: V.Spot, +y: A.Val,
  +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Val()}, +hp: {V.Place(w, u, rs) == Some{p} : Maybe<&2, V.Spot>}, +hf: {V.Got(ps, p) == Some{y} : Val()}, ra: All(Reads(a, us, fs, ps, rs), rs, s, zs), re: All(Reads(e, us, fs, ps, rs), rs, s, zs), m: All(At.place(e, d, us, fs, ps, rs, p), rs, s, zs),
  t: Sigma<A.Val, v => {V.Sx(e, us, fs, ps, rs) == Some{v} : Val()} & {R.Go(d, us, fs, R.Upd.at(p, ps, v), rs) == Some{z} : End()}>, next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match m t:
    case Tuple{o, m2} Tuple{+v, Tuple{+he, h}}:
      put.spot(p, u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, fi, su, mi, y, v, V.at.place(p, u, a, n, L.Puts(V.Un(us, rs), vs), bs, rs, s, w, R.base(us, vs, fs, ps, bs, rs, s, r, su), R.value(a, n, us, vs, fs, ps, bs, rs, s, w, r, fi, su, hw), V.place(w, u, rs, s, p, hp)), hf,
        known(e, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, v, he, re), reads(a, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, ra, w, hw), h, o, then.some(A.Val, V.Sx(e, us, fs, ps, rs), v, x => Sites(d, us, fs, R.Upd.at(p, ps, x), rs), rs, s, zs, he, m2), next)

def put.old(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +w: A.Val, +p: V.Spot,
  +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Val()}, +hp: {V.Place(w, u, rs) == Some{p} : Maybe<&2, V.Spot>}, ra: All(Reads(a, us, fs, ps, rs), rs, s, zs), re: All(Reads(e, us, fs, ps, rs), rs, s, zs), m: All(At.value(u, e, d, us, fs, ps, rs, w), rs, s, zs),
  t: Sigma<A.Val, y => {V.Got(ps, p) == Some{y} : Val()} & {R.Put3(e, d, us, fs, ps, rs, p) == Some{z} : End()}>, next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match t:
    case (+y, (+hf, h)):
      put.value(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su, mi, w, p, y, hw, hp, hf, ra, re, then.some(V.Spot, V.Place(w, u, rs), p, q => At.place(e, d, us, fs, ps, rs, q), rs, s, zs, hp, m), Ro.bind.split(A.Val, R.State, V.Sx(e, us, fs, ps, rs), v => R.Go(d, us, fs, R.Upd.at(p, ps, v), rs), z, h), next)

def put.place(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +w: A.Val,
  +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Val()}, ra: All(Reads(a, us, fs, ps, rs), rs, s, zs), re: All(Reads(e, us, fs, ps, rs), rs, s, zs), m: All(At.value(u, e, d, us, fs, ps, rs, w), rs, s, zs),
  t: Sigma<V.Spot, p => {V.Place(w, u, rs) == Some{p} : Maybe<&2, V.Spot>} & {R.Put2(e, d, us, fs, ps, rs, p) == Some{z} : End()}>, next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match t:
    case (+p, (+hp, h)):
      put.old(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su, mi, w, p, hw, hp, ra, re, m, Ro.bind.split(A.Val, R.State, V.Got(ps, p), _ => R.Put3(e, d, us, fs, ps, rs, p), z, h), next)

def put.go(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j),
  t: Sigma<A.Val, w => {V.Sx(a, us, fs, ps, rs) == Some{w} : Val()} & {R.Put1(u, e, d, us, fs, ps, rs, w) == Some{z} : End()}>, +m: All(Sites(Sh.Code.put{u, a, e, d}, us, fs, ps, rs), rs, s, zs), next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.put{u, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match t:
    case (+w, (+hw, h)):
      +ta = Reads(a, us, fs, ps, rs)
      +te = Reads(e, us, fs, ps, rs)
      +tt = {Then(A.Val, V.Sx(a, us, fs, ps, rs), +x => At.value(u, e, d, us, fs, ps, rs, x)) : Places()}
      +m2 = {all.r(ta, And(te, tt), rs, s, zs, m) : All(And(te, tt), rs, s, zs)}
      put.place(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su, mi, w, hw, all.l(ta, And(te, tt), rs, s, zs, m), all.l(te, tt, rs, s, zs, m2), then.some(A.Val, V.Sx(a, us, fs, ps, rs), w, +x => At.value(u, e, d, us, fs, ps, rs, x), rs, s, zs, hw, all.r(te, tt, rs, s, zs, m2)),
        Ro.bind.split(V.Spot, R.State, V.Place(w, u, rs), +p => R.Put2(e, d, us, fs, ps, rs, p), z, h), next)

# what holds of one branch
def Turn(+c: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +zs: Zs()) -> Type:
  @+y: R.State -> {R.Go(c, us, fs, ps, rs) == Some{y} : End()} -> All(Sites(c, us, fs, ps, rs), rs, s, zs) -> Zo.Inside(Touch(c, n, L.Puts(V.Un(us, rs), vs), bs), zs)

def branch(q: Bool, +a: Sh.Code, +e: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +y: R.State, +rs: A.Areas(), +s: U32, +zs: Zs(), h: {Bool.pick(End(), q, R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs)) == Some{y} : End()}, m: All(Bool.pick(Places(), q, Sites(a, us, fs, ps, rs), Sites(e, us, fs, ps, rs)), rs, s, zs),
  na: Turn(a, n, us, vs, fs, ps, bs, rs, s, zs), ne: Turn(e, n, us, vs, fs, ps, bs, rs, s, zs)) -> Zo.Inside(Bool.pick(T.Touches(), q, Touch(a, n, L.Puts(V.Un(us, rs), vs), bs), Touch(e, n, L.Puts(V.Un(us, rs), vs), bs)), zs):
  match q:
    case True{}:
      na(y)(h)(m)
    case False{}:
      ne(y)(h)(m)

# the code after the branch
def if.rest(+m: Maybe<&2, Me.St>, y: R.State, +d: Sh.Code, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), x: R.Ends(m, y, vs, fs, bs, rs, s, b, j), h: {R.Go(d, R.State.us(y), fs, R.State.ps(y), rs) == Some{z} : End()}, a: All(Sites(d, R.State.us(y), fs, R.State.ps(y), rs), rs, s, zs),
  next: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(T.After(m, ws => cs => Touch(d, n, ws, cs)), zs):
  match y x:
    case R.State{+us, +ps} Tuple{+ds, Tuple{+run, Tuple{su, Tuple{mi, _}}}}:
      %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{L.Puts(V.Un(us, rs), vs), ds}}, run) : Zo.Inside(T.After(_, ws => cs => Touch(d, n, ws, cs)), zs)
      next(us)(ps)(ds)(su)(mi)(h)(a)

def If.sites(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas()) -> Places():
  And(Bool.pick(Places(), U32.is_ne(x, 0), Sites(a, us, fs, ps, rs), Sites(e, us, fs, ps, rs)), Then(R.State, Bool.pick(End(), U32.is_ne(x, 0), R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs)), +y => Sites(d, R.State.us(y), fs, R.State.ps(y), rs)))

def If.touch(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +ws: Xs(), +bs: Mm.Buffers) -> T.Touches():
  T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Touch(a, n, ws, bs), Touch(e, n, ws, bs)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), n, 0, 0, ws, bs), Me.Code.run(G.Group.slice(e), n, 0, 0, ws, bs)), us => ds => Touch(d, n, us, ds)))

def if.state(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(),
  t: Sigma<R.State, y => {Bool.pick(End(), U32.is_ne(x, 0), R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs)) == Some{y} : End()} & {R.Go(d, R.State.us(y), fs, R.State.ps(y), rs) == Some{z} : End()}>, +m: All(If.sites(x, a, e, d, us, fs, ps, rs), rs, s, zs),
  na: Turn(a, n, us, vs, fs, ps, bs, rs, s, zs), ne: Turn(e, n, us, vs, fs, ps, bs, rs, s, zs), ra: R.Turns(a, n, us, vs, fs, ps, bs, rs, s, b, j), re: R.Turns(e, n, us, vs, fs, ps, bs, rs, s, b, j), nd: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(If.touch(x, a, e, d, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match t:
    case (+y, (+h1, h2)):
      +ws = L.Puts(V.Un(us, rs), vs)
      +q = U32.is_ne(x, 0)
      +g = Bool.pick(End(), q, R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs))
      +p1 = Bool.pick(Places(), q, Sites(a, us, fs, ps, rs), Sites(e, us, fs, ps, rs))
      +p2 = {Then(R.State, g, +y1 => Sites(d, R.State.us(y1), fs, R.State.ps(y1), rs)) : Places()}
      +run = Bool.pick(Maybe<&2, Me.St>, q, R.Run(a, n, us, vs, bs, rs), R.Run(e, n, us, vs, bs, rs))
      Wi.both(Bool.pick(T.Touches(), q, Touch(a, n, ws, bs), Touch(e, n, ws, bs)), T.After(run, us1 => ds => Touch(d, n, us1, ds)), zs, branch(q, a, e, n, us, vs, fs, ps, bs, y, rs, s, zs, h1, all.l(p1, p2, rs, s, zs, m), na, ne),
        if.rest(run, y, d, n, vs, fs, bs, z, rs, s, b, j, zs, R.pick.ends(q, R.Run(a, n, us, vs, bs, rs), R.Run(e, n, us, vs, bs, rs), R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs), y, vs, fs, bs, rs, s, b, j, h1, ra(y), re(y)), h2,
          then.some(R.State, g, y, +y1 => Sites(d, R.State.us(y1), fs, R.State.ps(y1), rs), rs, s, zs, h1, all.r(p1, p2, rs, s, zs, m)), nd))

def if.go(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s),
  sp: Sigma<A.Val, v => {V.Sx(t, us, fs, ps, rs) == Some{v} : Val()} & {Maybe.bind(&2, R.State, R.State, Bool.pick(End(), U32.is_ne(A.Real(v, rs), 0), R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs)), +y => R.Go(d, R.State.us(y), fs, R.State.ps(y), rs)) == Some{z} : End()}>, +m: All(Sites(Sh.Code.if{t, a, e, d}, us, fs, ps, rs), rs, s, zs),
  na: Turn(a, n, us, vs, fs, ps, bs, rs, s, zs), ne: Turn(e, n, us, vs, fs, ps, bs, rs, s, zs), ra: R.Turns(a, n, us, vs, fs, ps, bs, rs, s, b, j), re: R.Turns(e, n, us, vs, fs, ps, bs, rs, s, b, j), nd: Next(d, n, vs, fs, z, rs, s, b, j, zs)) -> Zo.Inside(Touch(Sh.Code.if{t, a, e, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match sp:
    case (+v, (+ht, h)):
      +ws = L.Puts(V.Un(us, rs), vs)
      +t1 = Reads(t, us, fs, ps, rs)
      +t2 = {Then(A.Val, V.Sx(t, us, fs, ps, rs), +x => If.sites(A.Real(x, rs), a, e, d, us, fs, ps, rs)) : Places()}
      %Equal.sym(Maybe<&2, U32>, R.Num(t, n, us, vs, bs, rs), Some{A.Real(v, rs)}, R.value(t, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, ht)) : Zo.Inside(T.Both(Now(t, n, us, vs, bs, rs), T.Next(_, +x => If.touch(x, a, e, d, n, ws, bs))), zs)
      Wi.both(Now(t, n, us, vs, bs, rs), If.touch(A.Real(v, rs), a, e, d, n, ws, bs), zs, reads(t, n, us, vs, fs, ps, bs, rs, s, zs, r, fi, su, all.l(t1, t2, rs, s, zs, m), v, ht),
        if.state(A.Real(v, rs), a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, Ro.bind.split(R.State, R.State, Bool.pick(End(), U32.is_ne(A.Real(v, rs), 0), R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs)), +y => R.Go(d, R.State.us(y), fs, R.State.ps(y), rs), z, h),
          then.some(A.Val, V.Sx(t, us, fs, ps, rs), v, +x => If.sites(A.Real(x, rs), a, e, d, us, fs, ps, rs), rs, s, zs, ht, all.r(t1, t2, rs, s, zs, m)), na, ne, ra, re, nd))

# LAW: a code that runs on areas touches what Sites finds, and nothing else. b and j: any word that is not in the list ps, as in R.go
def touched(c: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: R.State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +zs: Zs(), +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), h: {R.Go(c, us, fs, ps, rs) == Some{z} : End()}, +m: All(Sites(c, us, fs, ps, rs), rs, s, zs)) ->
    Zo.Inside(Touch(c, n, L.Puts(V.Un(us, rs), vs), bs), zs):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+i, +e, +d}:
      set.if(R.May(i), i, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su, mi, {==}, h, m, +u1 => +p1 => +b1 => +s1 => +m1 => g => +a1 => touched(d, n, u1, vs, fs, p1, b1, z, rs, s, b, j, zs, r, fi, s1, m1, g, a1))
    case Sh.Code.put{+u, +a, +e, +d}:
      put.go(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su, mi, Ro.bind.split(A.Val, R.State, V.Sx(a, us, fs, ps, rs), +w => R.Put1(u, e, d, us, fs, ps, rs, w), z, h), m, +u1 => +p1 => +b1 => +s1 => +m1 => g => +a1 => touched(d, n, u1, vs, fs, p1, b1, z, rs, s, b, j, zs, r, fi, s1, m1, g, a1))
    case Sh.Code.if{+t, +a, +e, +d}:
      if.go(t, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, zs, r, fi, su,
        Ro.bind.split(A.Val, R.State, V.Sx(t, us, fs, ps, rs), +v => Maybe.bind(&2, R.State, R.State, Bool.pick(End(), U32.is_ne(A.Real(v, rs), 0), R.Go(a, us, fs, ps, rs), R.Go(e, us, fs, ps, rs)), +y => R.Go(d, R.State.us(y), fs, R.State.ps(y), rs)), z, h), m,
        +y => g => +a1 => touched(a, n, us, vs, fs, ps, bs, y, rs, s, b, j, zs, r, fi, su, mi, g, a1), +y => g => +a1 => touched(e, n, us, vs, fs, ps, bs, y, rs, s, b, j, zs, r, fi, su, mi, g, a1),
        +y => g => R.go(a, n, us, vs, fs, ps, bs, y, rs, s, b, j, r, fi, su, mi, g), +y => g => R.go(e, n, us, vs, fs, ps, bs, y, rs, s, b, j, r, fi, su, mi, g), +u1 => +p1 => +b1 => +s1 => +m1 => g => +a1 => touched(d, n, u1, vs, fs, p1, b1, z, rs, s, b, j, zs, r, fi, s1, m1, g, a1))
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(R.State, Zo.Inside(Touch(Sh.Code.switch{e, cs, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs), z, h)
    case Sh.Code.case{+a, +d}:
      K.none.some(R.State, Zo.Inside(Touch(Sh.Code.case{a, d}, n, L.Puts(V.Un(us, rs), vs), bs), zs), z, h)

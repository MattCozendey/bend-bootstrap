import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./board_text.bend as Bt
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# Code that is run once more
# ==========================
#
# Code that only sets variables changes no buffer. And when the variables have already what it sets, it changes nothing at all.

def Xs() -> Data:
  List<&2, U32>

def Run(+c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, n, 0, 0, vs, bs)

def none(-G: Type, +s: Me.St, h: {None{} == Some{s} : Maybe<&2, Me.St>}) -> G:
  K.none.some(Me.St, G, s, h)

def bufs(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, bs}:
      bs

def set.of(m: Maybe<&2, U32>, +i: U32, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, h: {Maybe.bind(&2, U32, Me.St, m, x => Run(d, n, Me.With(U32, vs, i, 0, x), bs)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
    next: @+x: U32 -> {Run(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {cs == bs : Mm.Buffers}) -> {cs == bs : Mm.Buffers}:
  match m:
    case None{}:
      none({cs == bs : Mm.Buffers}, Me.St{ws, cs}, h)
    case Some{+x}:
      next(x)(h)

# no buffer changes
def same(c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +o: L.Yes(L.Row.ok(c)), h: {Run(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {cs == bs : Mm.Buffers}:
  match c:
    case Sh.Code.end{}:
      Equal.sym(Mm.Buffers, bs, cs, Equal.cong(Me.St, Mm.Buffers, s => bufs(s), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)))
    case Sh.Code.set{+i, +e, +d}:
      set.of(Me.Exp.eval(e, n, vs, bs), i, d, n, vs, bs, ws, cs, h, +x => a => same(d, n, Me.With(U32, vs, i, 0, x), bs, ws, cs, K.and.r(L.Ok(i), L.Row.ok(d), o), a))
    case Sh.Code.put{+a, +b, +e, +d}:
      K.ff({cs == bs : Mm.Buffers}, o)
    case Sh.Code.if{+a, +b, +e, +d}:
      K.ff({cs == bs : Mm.Buffers}, o)
    case Sh.Code.switch{+a, +b, +d}:
      K.ff({cs == bs : Mm.Buffers}, o)
    case Sh.Code.case{+a, +d}:
      K.ff({cs == bs : Mm.Buffers}, o)

def ends(+c: Sh.Code, +n: U32, +us: V.Facts(), +p1: V.Cells(), +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +o: L.Yes(L.Row.ok(G.Group.slice(c))), +e: L.Has.all(V.Un(us, rs), vs), x: R.Ends(R.Run(c, n, Nil{}, vs, bs, rs), R.State{us, p1}, vs, fs, bs, rs, s, b, j)) ->
    {Run(G.Group.slice(c), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  match x:
    case (+cs, (+go, _)):
      %same(G.Group.slice(c), n, vs, bs, L.Puts(V.Un(us, rs), vs), cs, o, go) : {Run(G.Group.slice(c), n, vs, bs) == Some{Me.St{vs, _}} : Maybe<&2, Me.St>}
      %L.selfs(V.Un(us, rs), vs, e) : {Run(G.Group.slice(c), n, vs, bs) == Some{Me.St{_, cs}} : Maybe<&2, Me.St>}
      go

# THE VARIABLES HAVE WHAT c SETS, so c changes nothing. us: what it sets
def again(+c: Sh.Code, +n: U32, +us: V.Facts(), +p1: V.Cells(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(Nil{}, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, 2, 0), +o: L.Yes(L.Row.ok(G.Group.slice(c))), +e: L.Has.all(V.Un(us, rs), vs),
    h: {R.Go(c, Nil{}, fs, ps, rs) == Some{R.State{us, p1}} : Maybe<&2, R.State>}) -> {Run(G.Group.slice(c), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  ends(c, n, us, p1, vs, fs, bs, rs, s, 2, 0, o, e, R.go(c, n, Nil{}, vs, fs, ps, bs, R.State{us, p1}, rs, s, 2, 0, r, fi, su, mi, h))

# One set after the other
# -----------------------

# c changes nothing. As the shader has it, with its slice in it
def Still(+c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  {Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

# the variable i has the value of e, and d changes nothing
def still.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +x: U32, he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, hv: Bt.Vars.has(vs, i, x), hd: Still(d, n, vs, bs)) -> Still(Sh.Code.set{i, e, d}, n, vs, bs):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{x}, he) : {Maybe.bind(&2, U32, Me.St, _, y => Run(d, n, Me.With(U32, vs, i, 0, y), bs)) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
  %Equal.sym(Xs(), Me.With(U32, vs, i, 0, x), vs, L.with.self(vs, i, 0, x, hv)) : {Run(d, n, _, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
  hd

def still.seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, ha: Still(a, n, vs, bs), hd: Still(d, n, vs, bs)) -> Still(G.Seq(a, d), n, vs, bs):
  Equal.trans(Maybe<&2, Me.St>, Run(G.Seq(a, d), n, vs, bs), Run(d, n, vs, bs), Some{Me.St{vs, bs}}, L.seq(a, d, n, vs, bs, vs, bs, ha), hd)

# The other way round
# -------------------
#
# When code that only sets variables changes nothing, each variable has already what the code sets it to.

def Free(c: Sh.Code, +i: U32) -> Bool:
  match c:
    case Sh.Code.set{+j, _, d}:
      Bool.and(Bool.not(U32.is_eq(j, i)), Free(d, i))
    case _:
      True{}

def not.no(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def vars(s: Me.St) -> Xs():
  match s:
    case Me.St{vs, _}:
      vs

def kept.of(m: Maybe<&2, U32>, +i: U32, +j: U32, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +ne: {U32.is_eq(j, i) == False{} : Bool}, h: {Maybe.bind(&2, U32, Me.St, m, x => Run(d, n, Me.With(U32, vs, j, 0, x), bs)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
    next: @+x: U32 -> {Run(d, n, Me.With(U32, vs, j, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {Me.At(U32, ws, i, 0) == Me.At(U32, Me.With(U32, vs, j, 0, x), i, 0) : Maybe<&2, U32>}) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match m:
    case None{}:
      none({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, Me.St{ws, cs}, h)
    case Some{+x}:
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, Me.With(U32, vs, j, 0, x), i, 0), Me.At(U32, vs, i, 0), next(x)(h), L.with.other(vs, j, i, 0, x, ne))

# a variable that the code does not set
def kept(c: Sh.Code, +i: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +o: L.Yes(L.Row.ok(c)), +f: L.Yes(Free(c, i)), h: {Run(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match c:
    case Sh.Code.end{}:
      Equal.cong(Me.St, Maybe<&2, U32>, s => Me.At(U32, vars(s), i, 0), Me.St{ws, cs}, Me.St{vs, bs}, Equal.sym(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)))
    case Sh.Code.set{+j, +e, +d}:
      kept.of(Me.Exp.eval(e, n, vs, bs), i, j, d, n, vs, bs, ws, cs, not.no(U32.is_eq(j, i), K.and.l(Bool.not(U32.is_eq(j, i)), Free(d, i), f)), h,
        +x => a => kept(d, i, n, Me.With(U32, vs, j, 0, x), bs, ws, cs, K.and.r(L.Ok(j), L.Row.ok(d), o), K.and.r(Bool.not(U32.is_eq(j, i)), Free(d, i), f), a))
    case Sh.Code.put{+a, +b, +e, +d}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, o)
    case Sh.Code.if{+a, +b, +e, +d}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, o)
    case Sh.Code.switch{+a, +b, +d}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, o)
    case Sh.Code.case{+a, +d}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, o)

# THE FIRST SET: the variable i has the value of e, and the rest changes nothing
def still.first(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +x: U32, +r: L.Room(vs), +k: L.Yes(L.Ok(i)), +o: L.Yes(L.Row.ok(d)), +f: L.Yes(Free(d, i)), +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, h: Still(Sh.Code.set{i, e, d}, n, vs, bs)) ->
    K.P2(Bt.Vars.has(vs, i, x), Still(d, n, vs, bs)):
  +ws = Me.With(U32, vs, i, 0, x)
  +run = {(%he : {Maybe.bind(&2, U32, Me.St, _, y => Run(d, n, Me.With(U32, vs, i, 0, y), bs)) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}; h) : {Run(d, n, ws, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}}
  +has = {Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, ws, i, 0), Some{x}, kept(d, i, n, ws, bs, vs, bs, o, f, run), L.with.same(vs, i, 0, x, L.there(vs, i, r, k))) : Bt.Vars.has(vs, i, x)}
  (has, (%L.with.self(vs, i, 0, x, has) : {Run(d, n, _, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}; run))

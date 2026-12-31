# The names in a program for lanes
# =================================
#
# The names of a program are those of its places (Named of ../../../../Compiler/Select/proofs/find.bend). In a program for lanes a home also has new blocks behind its own (../group.bend, Blocks.early), whose names are not
# those of their places. Here is what is asked of the homes instead: each block is one of its home, and no name comes twice, so each one is found by its own name. The start has no new blocks.
# Named of the ordinary compiler gives this (weak), and the function of each block is found as there (found).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/walks.bend as Ws
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lane_funs.bend as La
import ./lanes_names.bend as On

def Bs() -> Data:
  List<&2, Fl.Block>

# What is asked
# -------------

def Of(+b: Fl.Block, +h: Nt.Home) -> Bool:
  Nt.Home.is_eq(h, Fo.Fn.home(F.Name.of(b)))

def Ofs(bs: Bs(), +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Of(b, h) && Ofs(rest, h)

# each block of bs is one of the home h, and no name comes twice
def Held(+bs: Bs(), +h: Nt.Home) -> Bool:
  Ofs(bs, h) && On.Apart(bs)

# as Fs.Parts.are_named
def Parts.named(ps: List<&2, Fs.Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, h)) && Held(bs, h) && Parts.named(rest)

def Named(+st: Bs(), +ps: List<&2, Fs.Part>) -> Data:
  K.P2(F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), F.T(Parts.named(ps)))

# as Ss.Fix.fine, for a program for lanes
def Fix.fine(x: Ss.Fix) -> Data:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Gc.And(Gc.Layout.fine(y), Gc.And(Named(st, ps), Ss.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))))

# The ordinary compiler gives it
# ------------------------------

def of.home(b: Fl.Block, +h: Nt.Home, +u: Nat, a: F.T(Fl.Block.is_at(b, Nt.Home.fn(h, u)))) -> F.T(Of(b, h)):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Sam.fn.eq(f, Nt.Home.fn(h, u), a)) : F.T(Nt.Home.is_eq(h, Fo.Fn.home(_)))
      %Equal.sym(Nt.Home, Fo.Fn.home(Nt.Home.fn(h, u)), h, Fo.home.fn(h, u)) : F.T(Nt.Home.is_eq(h, _))
      Sam.home.refl(h)

def ofs.home(bs: Bs(), +h: Nt.Home, +u: Nat, +a: F.T(Fs.Blocks.are_of(bs, h, u))) -> F.T(Ofs(bs, h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +one = Fl.Block.is_at(b, Nt.Home.fn(h, u))
      +two = Fs.Blocks.are_of(rest, h, 1n+u)
      K.and.i(Of(b, h), Ofs(rest, h), of.home(b, h, u, K.and.l(one, two, a)), ofs.home(rest, h, 1n+u, K.and.r(one, two, a)))

def held(+bs: Bs(), +h: Nt.Home, +u: Nat, +a: F.T(Fs.Blocks.are_of(bs, h, u))) -> F.T(Held(bs, h)):
  K.and.i(Ofs(bs, h), On.Apart(bs), ofs.home(bs, h, u, a), On.home.apart(bs, h, u, a))

def weak.parts(ps: List<&2, Fs.Part>, +n: F.T(Fs.Parts.are_named(ps))) -> F.T(Parts.named(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t2 = Bool.not(Fs.Parts.has(rest, h))
      K.and.i(t1 && t2 && Held(bs, h), Parts.named(rest), K.and.i(t1 && t2, Held(bs, h), K.and.i(t1, t2, Fo.named.rt(h, bs, rest, n), Fo.named.no(h, bs, rest, n)), held(bs, h, 0n, Fo.named.of(h, bs, rest, n))), weak.parts(rest, Fo.named.rest(h, bs, rest, n)))

# LEMMA: the names of the places are such names
def weak(+st: Bs(), +ps: List<&2, Fs.Part>, n: F.Named(st, ps)) -> Named(st, ps):
  (a, b) = n
  (a, weak.parts(ps, b))

def fine.weak(x: Ss.Fix, f: Ss.Fix.fine(x)) -> Fix.fine(x):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (a, (b, c)) = f
      (a, (weak(st, ps, b), c))

# In one home
# -----------

def other.at(b: Bool, +x: Fl.Block, +y: Fl.Block, e: {Fl.Block.is_at(x, F.Name.of(y)) == b : Bool}, h: {Fl.Block.is_at(y, F.Name.of(x)) == False{} : Bool}) -> {b == False{} : Bool}:
  On.turn.if(b, x, y, e, h)

# a block has not the name of one behind which it is not there
def lacks.get(bs: Bs(), +f: Nt.Fn, u: Nat, +x: Fl.Block, +l: F.T(On.Lacks(bs, f)), e: Ws.At(bs, u, x)) -> {Fl.Block.is_at(x, f) == False{} : Bool}:
  match bs u:
    case Nil{} _:
      K.none.some(Fl.Block, {Fl.Block.is_at(x, f) == False{} : Bool}, x, e)
    case Con{+b, +rest} 0n:
      %K.some.inj(Fl.Block, b, x, e) : {Fl.Block.is_at(_, f) == False{} : Bool}
      K.not.t(Fl.Block.is_at(b, f), K.and.l(Bool.not(Fl.Block.is_at(b, f)), On.Lacks(rest, f), l))
    case Con{+b, +rest} 1n+p:
      lacks.get(rest, f, p, x, K.and.r(Bool.not(Fl.Block.is_at(b, f)), On.Lacks(rest, f), l), e)

# the block at a place is found by its name
def get.find(bs: Bs(), u: Nat, +x: Fl.Block, +a: F.T(On.Apart(bs)), +e: Ws.At(bs, u, x)) -> {Fl.Block.find(bs, F.Name.of(x)) == Some{x} : Maybe<&2, Fl.Block>}:
  match bs u:
    case Nil{} _:
      K.none.some(Fl.Block, {Fl.Block.find(Nil{}, F.Name.of(x)) == Some{x} : Maybe<&2, Fl.Block>}, x, e)
    case Con{+b, +rest} 0n:
      %K.some.inj(Fl.Block, b, x, e) : {Fl.Block.find(Con{b, rest}, F.Name.of(_)) == Some{_} : Maybe<&2, Fl.Block>}
      On.find.here(b, rest)
    case Con{+b, +rest} 1n+(+p):
      +l = K.and.l(On.Lacks(rest, F.Name.of(b)), On.Apart(rest), a)
      On.once.if(Fl.Block.is_at(b, F.Name.of(x)), b, F.Name.of(x), rest, x, other.at(Fl.Block.is_at(b, F.Name.of(x)), b, x, {==}, lacks.get(rest, F.Name.of(b), p, x, l, e)), get.find(rest, p, x, K.and.r(On.Lacks(rest, F.Name.of(b)), On.Apart(rest), a), e))

def in.all(+h: Nt.Home, +pre: Bs(), +bs: Bs(), +post: Bs(), +u: Nat, +v: Nat, +x: Fl.Block, +a: F.T(Fo.Apart(pre, h)), +n: F.T(On.Apart(bs)), +q: {F.Name.of(x) == Nt.Home.fn(h, v) : Nt.Fn}, e: Ws.At(bs, u, x)) -> Fo.In(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), x):
  +f = Nt.Home.fn(h, v)
  +rest = List.append(&2, Fl.Block, bs, post)
  +e2 = {(%q : {Fl.Block.find(bs, _) == Some{x} : Maybe<&2, Fl.Block>}; get.find(bs, u, x, n, e)) : {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}}
  %Equal.sym(Nt.Fn, F.Name.of(x), f, q) : {Fl.Block.find(List.append(&2, Fl.Block, pre, rest), _) == Some{x} : Maybe<&2, Fl.Block>}
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, pre, rest), f), Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f)), Some{x}, F.block.app(pre, rest, f),
    Equal.trans(Maybe<&2, Fl.Block>, Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f)), Fl.Block.find(rest, f), Some{x}, Fo.or.none(Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f), Fo.find.none(pre, h, v, a)),
      Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f)), Some{x}, F.block.app(bs, post, f), Fo.or.some(Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f), x, e2))))

# the selection asks for the names of the two frames of Array.new too (Sl.Blocks.has), so their places do not count
def blks(+h: Nt.Home, +fn: Nt.Fn, +u: Nat, +v: Nat, +pre: Bs(), +bs: Bs(), +post: Bs(), +a: F.T(Fo.Apart(pre, h)), +n: F.T(Held(bs, h)), g: Ws.Has(Ws.New{h, fn, u, v}, bs)) ->
  Fo.Blks(Ws.New{h, fn, u, v}, List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post))):
  (g0, g1) = g
  +o = K.and.r(Ofs(bs, h), On.Apart(bs), n)
  (in.all(h, pre, bs, post, u, u, Ws.First(Ws.New{h, fn, u, v}), a, o, {==}, g0), in.all(h, pre, bs, post, v, v, Ws.Second(Ws.New{h, fn, u, v}), a, o, {==}, g1))

def first.home(b: Fl.Block, +rest: Bs()) -> {Fo.Fn.home(F.Name.of(b)) == Sl.Blocks.home(Con{b, rest}) : Nt.Home}:
  match b:
    case Fl.Block{Nt.Fn.def{_, _, _}, _, _, _}:
      {==}
    case Fl.Block{Nt.Fn.rt{_}, _, _, _}:
      {==}

def home.of(+b: Fl.Block, +rest: Bs(), +h: Nt.Home, o: F.T(Of(b, h))) -> {Sl.Blocks.home(Con{b, rest}) == h : Nt.Home}:
  %first.home(b, rest) : {_ == h : Nt.Home}
  Equal.sym(Nt.Home, h, Fo.Fn.home(F.Name.of(b)), Sam.home.eq(h, Fo.Fn.home(F.Name.of(b)), o))

def apart.go(bs: Bs(), +g: Nt.Home, +n: F.T(Ofs(bs, g)), +h: Nt.Home, +no: F.T(Bool.not(Nt.Home.is_eq(h, g)))) -> F.T(Fo.Apart(bs, h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Bool.not(Nt.Home.is_eq(h, Fo.Fn.home(F.Name.of(b)))), Fo.Apart(rest, h),
        (%Sam.home.eq(g, Fo.Fn.home(F.Name.of(b)), K.and.l(Of(b, g), Ofs(rest, g), n)) : F.T(Bool.not(Nt.Home.is_eq(h, _))); no), apart.go(rest, g, K.and.r(Of(b, g), Ofs(rest, g), n), h, no))

def apart.of(+bs: Bs(), +g: Nt.Home, +n: F.T(Held(bs, g)), +h: Nt.Home, +no: F.T(Bool.not(Nt.Home.is_eq(h, g)))) -> F.T(Fo.Apart(bs, h)):
  apart.go(bs, g, K.and.l(Ofs(bs, g), On.Apart(bs), n), h, no)

# The functions of the parts: as in Fo
# ------------------------------------

def got.made(+h: Nt.Home, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Fo.Apart(pre, h)), +n: F.T(Held(bs, h)), +x: Fl.Block, +g: Nt.Fun, m: Ws.Made(h, bs, x, g)) ->
  Fo.Fun.of(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), x, g):
  match m:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{Tuple{+fn, Tuple{+u, Tuple{+v, Tuple{hs, eb}}}}, eg}}:
      Inr{(Ws.New{h, fn, u, v}, (blks(h, fn, u, v, pre, bs, post, a, n, hs), (eb, eg)))}

def got.rel(n: Maybe<&2, Nt.Fun>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Fo.Apart(pre, h)), +na: F.T(Held(bs, h)), +x: Fl.Block, r: Fo.Rel(h, bs, Some{x}, n)) ->
  Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), n, x):
  match n:
    case None{}:
      Empty.absurd(Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), None{}, x), r)
    case Some{+g}:
      (g, ({==}, got.made(h, pre, bs, post, a, na, x, g, r)))

def part.got(bs: List<&2, Fl.Block>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Fo.Apart(pre, h)), +n: F.T(Held(bs, h)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), Nt.Fun.find(Sl.Blocks.sel(bs), f), x):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, Nil{}, post)), Nt.Fun.find(Sl.Blocks.sel(Nil{}), f), x), x, e)
    case Con{+b, +rest}:
      +eh = home.of(b, rest, h, K.and.l(Of(b, h), Ofs(rest, h), K.and.l(Ofs(Con{b, rest}, h), On.Apart(Con{b, rest}), n)))
      got.rel(Nt.Fun.find(Sl.Blocks.sel(Con{b, rest}), f), h, pre, Con{b, rest}, post, a, n, x, (%e : Fo.Rel(h, Con{b, rest}, _, Nt.Fun.find(Sl.Blocks.sel(Con{b, rest}), f)); Fo.rel.home(Con{b, rest}, h, f, eh)))

def free.app(ps: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +g: Nt.Home, +n: F.T(Held(bs, g)), +no: F.T(Bool.not(Fs.Parts.has(ps, g))), fr: Fo.Free(pre, ps)) -> Fo.Free(List.append(&2, Fl.Block, pre, bs), ps):
  match ps fr:
    case Nil{} _:
      Unit{}
    case Con{Fs.Part{+h, _}, +rest} Tuple{a, c}:
      (Fo.apart.app(pre, bs, h, a, apart.of(bs, g, n, h, Fo.or.no.l(Nt.Home.is_eq(h, g), Fs.Parts.has(rest, g), no))), free.app(rest, pre, bs, g, n, Fo.or.no.r(Nt.Home.is_eq(h, g), Fs.Parts.has(rest, g), no), c))

def named.no(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Parts.named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Bool.not(Fs.Parts.has(rest, h))):
  K.and.r(Fo.t0(h), Bool.not(Fs.Parts.has(rest, h)), K.and.l(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)), Held(bs, h), K.and.l(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Held(bs, h), Parts.named(rest), n)))

def named.rt(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Parts.named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Fo.t0(h)):
  K.and.l(Fo.t0(h), Bool.not(Fs.Parts.has(rest, h)), K.and.l(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)), Held(bs, h), K.and.l(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Held(bs, h), Parts.named(rest), n)))

def named.of(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Parts.named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Held(bs, h)):
  K.and.r(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)), Held(bs, h), K.and.l(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Held(bs, h), Parts.named(rest), n))

def named.rest(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Parts.named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Parts.named(rest)):
  K.and.r(Fo.t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Held(bs, h), Parts.named(rest), n)

def parts.or(m: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +a: F.T(Fo.Apart(pre, h)), +n: F.T(Held(bs, h)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>},
  +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(rest), f)) == Some{x} : Maybe<&2, Fl.Block>},
  next: {Fl.Block.find(Fs.Parts.blocks(rest), f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(List.append(&2, Fl.Block, List.append(&2, Fl.Block, pre, bs), Fs.Parts.blocks(rest)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x)) ->
  Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), x):
  match m:
    case Some{+b}:
      Fo.got.or(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x,
        part.got(bs, h, pre, Fs.Parts.blocks(rest), a, n, f, x, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{b}, Some{x}, e, g)))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Sl.Blocks.sel(bs), f), None{}, Fo.part.none(bs, f, e)) :
        Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), x)
      %K.app.assoc(Fl.Block, pre, bs, Fs.Parts.blocks(rest)) : Fo.Got(_, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x)
      next(g)

def parts.go(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, +a: F.T(Fo.Apart(pre, h)), +no: F.T(Bool.not(Fs.Parts.has(rest, h))), +nb: F.T(Held(bs, h)), +nr: F.T(Parts.named(rest)), +g: {Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), f) == Some{x} : Maybe<&2, Fl.Block>},
  next: @+no: F.T(Bool.not(Fs.Parts.has(rest, h))) -> @+nb: F.T(Held(bs, h)) -> @+nr: F.T(Parts.named(rest)) -> @e: {Fl.Block.find(Fs.Parts.blocks(rest), f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(List.append(&2, Fl.Block, List.append(&2, Fl.Block, pre, bs), Fs.Parts.blocks(rest)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x)) ->
  Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Nt.Fun.find(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest))), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest))), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), F.fun.app(Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest)), f)) :
    Fo.Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), _, x)
  parts.or(Fl.Block.find(bs, f), bs, h, pre, rest, a, nb, f, x, {==}, (%F.block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g), e => next(no, nb, nr, e))

def parts.got(ps: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, fr: Fo.Free(pre, ps), +n: F.T(Parts.named(ps)), +g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Fo.Got(List.append(&2, Fl.Block, pre, Fs.Parts.blocks(ps)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x):
  match ps fr:
    case Nil{} _:
      K.none.some(Fl.Block, Fo.Got(List.append(&2, Fl.Block, pre, Nil{}), None{}, x), x, g)
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, +c}:
      parts.go(h, bs, rest, pre, f, x, a, named.no(h, bs, rest, n), named.of(h, bs, rest, n), named.rest(h, bs, rest, n), g, +no => +nb => +nr => e => parts.got(rest, List.append(&2, Fl.Block, pre, bs), f, x, free.app(rest, pre, bs, h, nb, no, c), nr, e))

def pre.free(ps: List<&2, Fs.Part>, +st: List<&2, Fl.Block>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Parts.named(ps))) -> Fo.Free(Fo.Pre(st), ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +no = named.rt(h, bs, rest, n)
      (Fo.apart.app(F.Prog.rt(), st, h, Fo.rt.apart(h, no), Fo.apart.of(st, Nt.Home.rt{}, Fs.Prog.start(), a, h, no)), pre.free(rest, st, a, named.rest(h, bs, rest, n)))

def own.or(m: Maybe<&2, Fl.Block>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Parts.named(ps)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(st, f) == m : Maybe<&2, Fl.Block>},
  +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), x):
  match m:
    case Some{+b}:
      Fo.got.or(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x,
        Fo.st.got(st, Fs.Prog.blocks(Fs.Prog{st, ps}), f, x, a, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(st, f), Some{b}, Some{x}, e, g)))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Sl.Blocks.sel(st), f), None{}, Fo.part.none(st, f, e)) : Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), x)
      %Fo.pre.eq(st, ps) : Fo.Got(_, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x)
      parts.got(ps, Fo.Pre(st), f, x, pre.free(ps, st, a, n), n, g)

def own.got(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Parts.named(ps)), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(F.Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Fo.Own.funs(st, ps), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Fo.Own.funs(st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), F.fun.app(Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), f)) :
    Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), _, x)
  own.or(Fl.Block.find(st, f), st, ps, a, n, f, x, {==}, (%F.block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g))

def own.take(+st: Bs(), +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(F.Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Fo.Got(La.Blocks(st, ps), Nt.Fun.find(Fo.Own.funs(st, ps), f), x):
  (+a, +n) = named
  own.got(st, ps, a, n, f, x, g)

# No function of the runtime has such a name: as in La
# ----------------------------------------------------

def low.name(f: Nt.Fn, +h: Nt.Home, o: F.T(Nt.Home.is_eq(h, Fo.Fn.home(f))), +no: F.T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> F.T(La.is_low(f)):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      K.ff(F.T(La.is_low(Nt.Fn.rt{u})), (%o : F.T(Bool.not(_)); no))

def low.home(bs: Bs(), +h: Nt.Home, +f: Nt.Fn, +x: Fl.Block, +n: F.T(Ofs(bs, h)), +nr: F.T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(La.is_low(f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, F.T(La.is_low(f)), x, g)
    case Con{+b, +rest}:
      La.low.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), f, x, {==}, low.name(F.Name.of(b), h, K.and.l(Of(b, h), Ofs(rest, h), n), nr), g, e => low.home(rest, h, f, x, K.and.r(Of(b, h), Ofs(rest, h), n), nr, e))

def low.parts(ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +n: F.T(Parts.named(ps)), g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(La.is_low(f)):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, F.T(La.is_low(f)), x, g)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Held(bs, h)
      +n2 = K.and.l(t2, Parts.named(rest), n)
      La.low.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f), f, x,
        (%F.block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
        e => low.home(bs, h, f, x, K.and.l(Ofs(bs, h), On.Apart(bs), K.and.r(t1, Held(bs, h), n2)), K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Held(bs, h), n2)), e),
        e => low.parts(rest, f, x, K.and.r(t2, Parts.named(rest), n), e))

def low.found(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +x: Fl.Block, g: {Fl.Block.find(F.Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(La.is_low(f)):
  (n, m) = named
  La.low.or(Fl.Block.find(st, f), Fl.Block.find(Fs.Parts.blocks(ps), f), f, x, (%F.block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
    e => La.low.st(st, Fs.Prog.start(), f, x, n, {==}, few, e), e => low.parts(ps, f, x, m, e))

def found.if(m: Maybe<&2, Fl.Block>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +x: Fl.Block,
  +e: {Fl.Block.find(F.Prog.rt(), f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Fo.Got(La.Blocks(st, ps), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rl.Runtime.funs(y), f), Nt.Fun.find(Fo.Own.funs(st, ps), f)), x):
  match m:
    case Some{+b}:
      Fo.got.or(La.Blocks(st, ps), Nt.Fun.find(Rl.Runtime.funs(y), f), Nt.Fun.find(Fo.Own.funs(st, ps), f), x,
        (Sl.Block.fun(x), (F.in.find(F.Prog.rt(), Rl.Runtime.funs(y), f, x, La.rt.in(y), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(F.Prog.rt(), f), Some{b}, Some{x}, e, g)), Inl{{==}})))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Rl.Runtime.funs(y), f), None{}, La.rt.none(f, y, low.found(st, ps, named, few, f, x, g))) : Fo.Got(La.Blocks(st, ps), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Fo.Own.funs(st, ps), f)), x)
      own.take(st, ps, named, f, x, g)

# FACT: the function of a block is in a program for lanes, also of a new one
def found(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: Named(st, ps), +few: La.Few(st), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(La.Blocks(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Fo.Got(La.Blocks(st, ps), Nt.Fun.find(La.Funs(y, st, ps), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(La.Funs(y, st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rl.Runtime.funs(y), f), Nt.Fun.find(Fo.Own.funs(st, ps), f)), Fo.funs.find(Rl.Runtime.funs(y), Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), f)) :
    Fo.Got(La.Blocks(st, ps), _, x)
  found.if(Fl.Block.find(F.Prog.rt(), f), y, st, ps, named, few, f, x, {==},
    (%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>};
     %F.prog.blocks(st, ps) : {Fl.Block.find(_, f) == Some{x} : Maybe<&2, Fl.Block>}; g))

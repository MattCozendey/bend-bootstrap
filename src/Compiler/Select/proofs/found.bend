# selection: the function that a call finds
# =========================================
#
# found: the function of a block of a program is the code of the block; or the block is Array.new,
# whose two frames are in the program too, and the function tries to make a flat array first.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./raw_spec.bend as Raw
import ./find.bend as F
import ./walks.bend as Ws
import ../../Native/proofs/same.bend as Sam

# What is found
# -------------

# all has the block b, under its name
def In(+all: List<&2, Fl.Block>, +b: Fl.Block) -> Data:
  {Fl.Block.find(all, F.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}

# the frames of Array.new are in all
def Blks(+t: Ws.New, +all: List<&2, Fl.Block>) -> Data:
  K.P2(In(all, Ws.First(t)), In(all, Ws.Second(t)))

# g is a function of the block b
def Fun.of(+all: List<&2, Fl.Block>, +b: Fl.Block, +g: Nt.Fun) -> Data:
  Either<&2, &2, {g == Sl.Block.fun(b) : Nt.Fun}, Sigma<&2, &2, Ws.New, +t => K.P2(Blks(t, all), K.P2({b == Ws.Start(t) : Fl.Block}, {g == Sl.Fun.fast(b) : Nt.Fun}))>>

def Got(+all: List<&2, Fl.Block>, +r: Maybe<&2, Nt.Fun>, +x: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Fun, +g => K.P2({r == Some{g} : Maybe<&2, Nt.Fun>}, Fun.of(all, x, g))>

# In one home
# -----------

def fast.at(b: Fl.Block, +f: Nt.Fn) -> {Nt.Fun.is_at(Sl.Fun.fast(b), f) == Fl.Block.is_at(b, f) : Bool}:
  match b:
    case Fl.Block{+g, _, +n, +c}:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      F.gen.at(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), g, 1n+n, f)

def made.at(+h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +g: Nt.Fun, +f: Nt.Fn, m: Ws.Made(h, all, b, g)) -> {Nt.Fun.is_at(g, f) == Fl.Block.is_at(b, f) : Bool}:
  match m:
    case Inl{e}:
      %Equal.sym(Nt.Fun, g, Sl.Block.fun(b), e) : {Nt.Fun.is_at(_, f) == Fl.Block.is_at(b, f) : Bool}
      F.block.at(b, f)
    case Inr{Tuple{_, e}}:
      %Equal.sym(Nt.Fun, g, Sl.Fun.fast(b), e) : {Nt.Fun.is_at(_, f) == Fl.Block.is_at(b, f) : Bool}
      fast.at(b, f)

# what is found in the functions of the blocks all, and in the blocks
def Rel(+h: Nt.Home, +all: List<&2, Fl.Block>, m: Maybe<&2, Fl.Block>, n: Maybe<&2, Nt.Fun>) -> Data:
  match m n:
    case None{} None{}:
      Unit
    case Some{b} Some{g}:
      Ws.Made(h, all, b, g)
    case _ _:
      Empty

def rel.if(hit: Bool, +h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +g: Nt.Fun, +m: Maybe<&2, Fl.Block>, +n: Maybe<&2, Nt.Fun>, a: Ws.Made(h, all, b, g), c: Rel(h, all, m, n)) ->
  Rel(h, all, Fl.Block.find.if(hit, b, _ => m), Nt.Fun.find.if(hit, g, _ => n)):
  match hit:
    case True{}:
      a
    case False{}:
      c

def rel(bs: List<&2, Fl.Block>, fs: List<&2, Nt.Fun>, +h: Nt.Home, +all: List<&2, Fl.Block>, +f: Nt.Fn, e: Ws.Each(h, all, bs, fs)) -> Rel(h, all, Fl.Block.find(bs, f), Nt.Fun.find(fs, f)):
  match bs fs e:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+b, +r} Con{+g, +s} Tuple{+m, c}:
      %Equal.sym(Bool, Nt.Fun.is_at(g, f), Fl.Block.is_at(b, f), made.at(h, all, b, g, f, m)) : Rel(h, all, Fl.Block.find.if(Fl.Block.is_at(b, f), b, _ => Fl.Block.find(r, f)), Nt.Fun.find.if(_, g, _ => Nt.Fun.find(s, f)))
      rel.if(Fl.Block.is_at(b, f), h, all, b, g, Fl.Block.find(r, f), Nt.Fun.find(s, f), m, rel(r, s, h, all, f, c))
    case Nil{} Con{+g, +s} e0:
      Empty.absurd(Rel(h, all, Fl.Block.find(Nil{}, f), Nt.Fun.find(Con{g, s}, f)), e0)
    case Con{+b, +r} Nil{} e0:
      Empty.absurd(Rel(h, all, Fl.Block.find(Con{b, r}, f), Nt.Fun.find(Nil{}, f)), e0)

# Names
# -----

def Fn.home(f: Nt.Fn) -> Nt.Home:
  match f:
    case Nt.Fn.def{s, k, _}:
      Nt.Home.def{s, k}
    case Nt.Fn.rt{_}:
      Nt.Home.rt{}

def Fn.num(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{_, _, u}:
      u
    case Nt.Fn.rt{u}:
      u

def home.fn(h: Nt.Home, +u: Nat) -> {Fn.home(Nt.Home.fn(h, u)) == h : Nt.Home}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def num.fn(h: Nt.Home, +u: Nat) -> {Fn.num(Nt.Home.fn(h, u)) == u : Nat}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

# no block of bs is one of the home h
def Apart(bs: List<&2, Fl.Block>, +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.not(Nt.Home.is_eq(h, Fn.home(F.Name.of(b)))) && Apart(rest, h)

def apart.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +h: Nt.Home, +a: F.T(Apart(as, h)), +b: F.T(Apart(bs, h))) -> F.T(Apart(List.append(&2, Fl.Block, as, bs), h)):
  match as:
    case Nil{}:
      b
    case Con{+c, +rest}:
      +one = Bool.not(Nt.Home.is_eq(h, Fn.home(F.Name.of(c))))
      K.and.i(one, Apart(List.append(&2, Fl.Block, rest, bs), h), K.and.l(one, Apart(rest, h), a), apart.app(rest, bs, h, K.and.r(one, Apart(rest, h), a), b))

# the blocks of another home are apart
def apart.of(bs: List<&2, Fl.Block>, +g: Nt.Home, +u: Nat, +n: F.T(Fs.Blocks.are_of(bs, g, u)), +h: Nt.Home, +no: F.T(Bool.not(Nt.Home.is_eq(h, g)))) -> F.T(Apart(bs, h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +one = Fl.Block.is_at(b, Nt.Home.fn(g, u))
      +two = Fs.Blocks.are_of(rest, g, 1n+u)
      +e = F.at.name(b, Nt.Home.fn(g, u), K.and.l(one, two, n))
      K.and.i(Bool.not(Nt.Home.is_eq(h, Fn.home(F.Name.of(b)))), Apart(rest, h),
        (%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(g, u), e) : F.T(Bool.not(Nt.Home.is_eq(h, Fn.home(_)))); %Equal.sym(Nt.Home, Fn.home(Nt.Home.fn(g, u)), g, home.fn(g, u)) : F.T(Bool.not(Nt.Home.is_eq(h, _))); no),
        apart.of(rest, g, 1n+u, K.and.r(one, two, n), h, no))

def apart.at(z: Bool, +b: Fl.Block, +h: Nt.Home, +u: Nat, +e: {Fl.Block.is_at(b, Nt.Home.fn(h, u)) == z : Bool}, no: F.T(Bool.not(Nt.Home.is_eq(h, Fn.home(F.Name.of(b)))))) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +q = F.at.name(b, Nt.Home.fn(h, u), e)
      +n1 = {(%q : F.T(Bool.not(Nt.Home.is_eq(h, Fn.home(_)))); no) : F.T(Bool.not(Nt.Home.is_eq(h, Fn.home(Nt.Home.fn(h, u)))))}
      +n2 = {(%home.fn(h, u) : F.T(Bool.not(Nt.Home.is_eq(h, _))); n1) : F.T(Bool.not(Nt.Home.is_eq(h, h)))}
      +n3 = {(%Sam.home.refl(h) : F.T(Bool.not(_)); n2) : F.T(Bool.not(True{}))}
      K.ff({True{} == False{} : Bool}, n3)

def find.none(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +a: F.T(Apart(bs, h))) -> {Fl.Block.find(bs, Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +one = Bool.not(Nt.Home.is_eq(h, Fn.home(F.Name.of(b))))
      %Equal.sym(Bool, Fl.Block.is_at(b, Nt.Home.fn(h, u)), False{}, apart.at(Fl.Block.is_at(b, Nt.Home.fn(h, u)), b, h, u, {==}, K.and.l(one, Apart(rest, h), a))) : {Fl.Block.find.if(_, b, _ => Fl.Block.find(rest, Nt.Home.fn(h, u))) == None{} : Maybe<&2, Fl.Block>}
      find.none(rest, h, u, K.and.r(one, Apart(rest, h), a))

# two numbers of one home
def num.no(z: Bool, +h: Nt.Home, +u: Nat, +w: Nat, e: {Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, w)) == z : Bool}, +lt: {Nat.is_eq(u, w) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +q = Equal.cong(Nt.Fn, Nat, f => Fn.num(f), Nt.Home.fn(h, u), Nt.Home.fn(h, w), Sam.fn.eq(Nt.Home.fn(h, u), Nt.Home.fn(h, w), e))
      +q2 = Equal.trans(Nat, u, Fn.num(Nt.Home.fn(h, u)), w, Equal.sym(Nat, Fn.num(Nt.Home.fn(h, u)), u, num.fn(h, u)), Equal.trans(Nat, Fn.num(Nt.Home.fn(h, u)), Fn.num(Nt.Home.fn(h, w)), w, q, num.fn(h, w)))
      +n1 = {(%q2 : {Nat.is_eq(_, w) == False{} : Bool}; lt) : {Nat.is_eq(w, w) == False{} : Bool}}
      Equal.trans(Bool, True{}, Nat.is_eq(w, w), False{}, Equal.sym(Bool, Nat.is_eq(w, w), True{}, K.eq.refl(w)), n1)

# The block at a place
# --------------------

def is.name(b: Fl.Block, +f: Nt.Fn) -> {Fl.Block.is_at(b, f) == Nt.Fn.is_eq(F.Name.of(b), f) : Bool}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def far(w: Nat, +v: Nat) -> {Nat.is_lt(v, 1n+Nat.add(w, v)) == True{} : Bool}:
  match w:
    case 0n:
      K.le.lt(v, 1n+v, K.le.refl(1n+v))
    case 1n+(+p):
      K.lt.succ(v, 1n+Nat.add(p, v), far(p, v))

def Placed(+bs: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block) -> Data:
  K.P2({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>})

def placed(bs: List<&2, Fl.Block>, +h: Nt.Home, +v: Nat, u: Nat, +x: Fl.Block, +n: F.T(Fs.Blocks.are_of(bs, h, v)), e: Ws.At(bs, u, x)) -> Placed(bs, Nt.Home.fn(h, Nat.add(u, v)), x):
  match bs u:
    case Nil{} +u0:
      K.none.some(Fl.Block, Placed(Nil{}, Nt.Home.fn(h, Nat.add(u0, v)), x), x, e)
    case Con{+b, +rest} 0n:
      +at = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), n)
      %K.some.inj(Fl.Block, b, x, e) : Placed(Con{b, rest}, Nt.Home.fn(h, v), _)
      (F.at.name(b, Nt.Home.fn(h, v), at), (%Equal.sym(Bool, Fl.Block.is_at(b, Nt.Home.fn(h, v)), True{}, at) : {Fl.Block.find.if(_, b, _ => Fl.Block.find(rest, Nt.Home.fn(h, v))) == Some{b} : Maybe<&2, Fl.Block>}; {==}))
    case Con{+b, +rest} 1n+(+w):
      +at = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), n)
      +f = Nt.Home.fn(h, 1n+Nat.add(w, v))
      +name = F.at.name(b, Nt.Home.fn(h, v), at)
      +both = {(%K.add.succ(w, v) : Placed(rest, Nt.Home.fn(h, _), x); placed(rest, h, 1n+v, w, x, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), n), e)) : Placed(rest, f, x)}
      +no = {(%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(h, v), name) : {Nt.Fn.is_eq(_, f) == False{} : Bool}; num.no(Nt.Fn.is_eq(Nt.Home.fn(h, v), f), h, v, 1n+Nat.add(w, v), {==}, K.lt.ne(v, 1n+Nat.add(w, v), far(w, v)))) : {Nt.Fn.is_eq(F.Name.of(b), f) == False{} : Bool}}
      (K.p2.fst({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(rest, f) == Some{x} : Maybe<&2, Fl.Block>}, both), (%Equal.sym(Bool, Fl.Block.is_at(b, f), False{}, Equal.trans(Bool, Fl.Block.is_at(b, f), Nt.Fn.is_eq(F.Name.of(b), f), False{}, is.name(b, f), no)) : {Fl.Block.find.if(_, b, _ => Fl.Block.find(rest, f)) == Some{x} : Maybe<&2, Fl.Block>}; K.p2.snd({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(rest, f) == Some{x} : Maybe<&2, Fl.Block>}, both)))

# In the program
# --------------

def or.none(-T: Data, +m: Maybe<&2, T>, +z: Maybe<&2, T>, e: {m == None{} : Maybe<&2, T>}) -> {Maybe.or(&2, T, m, z) == z : Maybe<&2, T>}:
  %Equal.sym(Maybe<&2, T>, m, None{}, e) : {Maybe.or(&2, T, _, z) == z : Maybe<&2, T>}
  {==}

def or.some(-T: Data, +m: Maybe<&2, T>, +z: Maybe<&2, T>, +x: T, e: {m == Some{x} : Maybe<&2, T>}) -> {Maybe.or(&2, T, m, z) == Some{x} : Maybe<&2, T>}:
  %Equal.sym(Maybe<&2, T>, m, Some{x}, e) : {Maybe.or(&2, T, _, z) == Some{x} : Maybe<&2, T>}
  {==}

def in.all(+h: Nt.Home, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +u: Nat, +x: Fl.Block, +a: F.T(Apart(pre, h)), +n: F.T(Fs.Blocks.are_of(bs, h, 0n)), e: Ws.At(bs, u, x)) ->
  In(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), x):
  +both = {(%K.add.zero(u) : Placed(bs, Nt.Home.fn(h, _), x); placed(bs, h, 0n, u, x, n, e)) : Placed(bs, Nt.Home.fn(h, u), x)}
  +f = Nt.Home.fn(h, u)
  +e1 = K.p2.fst({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}, both)
  +e2 = K.p2.snd({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}, both)
  +rest = List.append(&2, Fl.Block, bs, post)
  %Equal.sym(Nt.Fn, F.Name.of(x), f, e1) : {Fl.Block.find(List.append(&2, Fl.Block, pre, rest), _) == Some{x} : Maybe<&2, Fl.Block>}
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, pre, rest), f), Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f)), Some{x}, F.block.app(pre, rest, f),
    Equal.trans(Maybe<&2, Fl.Block>, Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f)), Fl.Block.find(rest, f), Some{x}, or.none(Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f), find.none(pre, h, u, a)),
      Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f)), Some{x}, F.block.app(bs, post, f), or.some(Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f), x, e2))))

def blks(+h: Nt.Home, +fn: Nt.Fn, +u: Nat, +v: Nat, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Apart(pre, h)), +n: F.T(Fs.Blocks.are_of(bs, h, 0n)), g: Ws.Has(Ws.New{h, fn, u, v}, bs)) ->
  Blks(Ws.New{h, fn, u, v}, List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post))):
  (g0, g1) = g
  (in.all(h, pre, bs, post, u, Ws.First(Ws.New{h, fn, u, v}), a, n, g0), in.all(h, pre, bs, post, v, Ws.Second(Ws.New{h, fn, u, v}), a, n, g1))

# the home of a list is that of its first block
def home.of(b: Fl.Block, +rest: List<&2, Fl.Block>, h: Nt.Home, +u: Nat, +n: F.T(Fl.Block.is_at(b, Nt.Home.fn(h, u)))) -> {Sl.Blocks.home(Con{b, rest}) == h : Nt.Home}:
  match b h:
    case Fl.Block{+g, +w, +m, +c} Nt.Home.def{+s, +k}:
      %Equal.sym(Nt.Fn, g, Nt.Fn.def{s, k, u}, Sam.fn.eq(g, Nt.Fn.def{s, k, u}, n)) : {Sl.Blocks.home(Con{Fl.Block{_, w, m, c}, rest}) == Nt.Home.def{s, k} : Nt.Home}
      {==}
    case Fl.Block{+g, +w, +m, +c} Nt.Home.rt{}:
      %Equal.sym(Nt.Fn, g, Nt.Fn.rt{u}, Sam.fn.eq(g, Nt.Fn.rt{u}, n)) : {Sl.Blocks.home(Con{Fl.Block{_, w, m, c}, rest}) == Nt.Home.rt{} : Nt.Home}
      {==}

# The functions of the parts
# --------------------------

def got.made(+h: Nt.Home, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Apart(pre, h)), +n: F.T(Fs.Blocks.are_of(bs, h, 0n)), +x: Fl.Block, +g: Nt.Fun, m: Ws.Made(h, bs, x, g)) ->
  Fun.of(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), x, g):
  match m:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{Tuple{+fn, Tuple{+u, Tuple{+v, Tuple{hs, eb}}}}, eg}}:
      Inr{(Ws.New{h, fn, u, v}, (blks(h, fn, u, v, pre, bs, post, a, n, hs), (eb, eg)))}

def got.rel(n: Maybe<&2, Nt.Fun>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Apart(pre, h)), +na: F.T(Fs.Blocks.are_of(bs, h, 0n)), +x: Fl.Block, r: Rel(h, bs, Some{x}, n)) ->
  Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), n, x):
  match n:
    case None{}:
      Empty.absurd(Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), None{}, x), r)
    case Some{+g}:
      (g, ({==}, got.made(h, pre, bs, post, a, na, x, g, r)))

def rel.home(+bs: List<&2, Fl.Block>, +h: Nt.Home, +f: Nt.Fn, +e: {Sl.Blocks.home(bs) == h : Nt.Home}) -> Rel(h, bs, Fl.Block.find(bs, f), Nt.Fun.find(Sl.Blocks.sel(bs), f)):
  %e : Rel(_, bs, Fl.Block.find(bs, f), Nt.Fun.find(Sl.Blocks.sel(bs), f))
  rel(bs, Sl.Blocks.sel(bs), Sl.Blocks.home(bs), bs, f, Ws.funs.are(bs))

def part.got(bs: List<&2, Fl.Block>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Apart(pre, h)), +n: F.T(Fs.Blocks.are_of(bs, h, 0n)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), Nt.Fun.find(Sl.Blocks.sel(bs), f), x):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, Nil{}, post)), Nt.Fun.find(Sl.Blocks.sel(Nil{}), f), x), x, e)
    case Con{+b, +rest}:
      +eh = home.of(b, rest, h, 0n, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 0n)), Fs.Blocks.are_of(rest, h, 1n), n))
      got.rel(Nt.Fun.find(Sl.Blocks.sel(Con{b, rest}), f), h, pre, Con{b, rest}, post, a, n, x, (%e : Rel(h, Con{b, rest}, _, Nt.Fun.find(Sl.Blocks.sel(Con{b, rest}), f)); rel.home(Con{b, rest}, h, f, eh)))

def rel.none(n: Maybe<&2, Nt.Fun>, -h: Nt.Home, -bs: List<&2, Fl.Block>, r: Rel(h, bs, None{}, n)) -> {n == None{} : Maybe<&2, Nt.Fun>}:
  match n:
    case None{}:
      {==}
    case Some{+g}:
      Empty.absurd({Some{g} == None{} : Maybe<&2, Nt.Fun>}, r)

def part.none(+bs: List<&2, Fl.Block>, +f: Nt.Fn, e: {Fl.Block.find(bs, f) == None{} : Maybe<&2, Fl.Block>}) -> {Nt.Fun.find(Sl.Blocks.sel(bs), f) == None{} : Maybe<&2, Nt.Fun>}:
  +h = Sl.Blocks.home(bs)
  rel.none(Nt.Fun.find(Sl.Blocks.sel(bs), f), h, bs, (%e : Rel(h, bs, _, Nt.Fun.find(Sl.Blocks.sel(bs), f)); rel.home(bs, h, f, {==})))

def got.or(-all: List<&2, Fl.Block>, +r: Maybe<&2, Nt.Fun>, +z: Maybe<&2, Nt.Fun>, -x: Fl.Block, g: Got(all, r, x)) -> Got(all, Maybe.or(&2, Nt.Fun, r, z), x):
  (+w, (e, i)) = g
  (w, (or.some(Nt.Fun, r, z, w, e), i))

# no block of pre is one of the homes of ps
def Free(+pre: List<&2, Fl.Block>, ps: List<&2, Fs.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Fs.Part{h, _}, rest}:
      K.P2(F.T(Apart(pre, h)), Free(pre, rest))

def or.no.l(a: Bool, b: Bool, h: F.T(Bool.not(Bool.or(a, b)))) -> F.T(Bool.not(a)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.no.r(a: Bool, b: Bool, h: F.T(Bool.not(Bool.or(a, b)))) -> F.T(Bool.not(b)):
  match a:
    case True{}:
      K.ff(F.T(Bool.not(b)), h)
    case False{}:
      h

def free.app(ps: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +g: Nt.Home, +n: F.T(Fs.Blocks.are_of(bs, g, 0n)), +no: F.T(Bool.not(Fs.Parts.has(ps, g))), fr: Free(pre, ps)) -> Free(List.append(&2, Fl.Block, pre, bs), ps):
  match ps fr:
    case Nil{} _:
      Unit{}
    case Con{Fs.Part{+h, _}, +rest} Tuple{a, c}:
      (apart.app(pre, bs, h, a, apart.of(bs, g, 0n, n, h, or.no.l(Nt.Home.is_eq(h, g), Fs.Parts.has(rest, g), no))), free.app(rest, pre, bs, g, n, or.no.r(Nt.Home.is_eq(h, g), Fs.Parts.has(rest, g), no), c))

# what a name says of the first part
def t0(h: Nt.Home) -> Bool:
  Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))

def named.no(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Bool.not(Fs.Parts.has(rest, h))):
  K.and.r(t0(h), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)))

def named.rt(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> F.T(t0(h)):
  K.and.l(t0(h), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)))

def named.of(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Fs.Blocks.are_of(bs, h, 0n)):
  K.and.r(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n))

def named.rest(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Fs.Parts.are_named(rest)):
  K.and.r(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)

def parts.or(m: Maybe<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +a: F.T(Apart(pre, h)), +n: F.T(Fs.Blocks.are_of(bs, h, 0n)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>},
  +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(rest), f)) == Some{x} : Maybe<&2, Fl.Block>},
  next: {Fl.Block.find(Fs.Parts.blocks(rest), f) == Some{x} : Maybe<&2, Fl.Block>} -> Got(List.append(&2, Fl.Block, List.append(&2, Fl.Block, pre, bs), Fs.Parts.blocks(rest)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x)) ->
  Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), x):
  match m:
    case Some{+b}:
      got.or(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x,
        part.got(bs, h, pre, Fs.Parts.blocks(rest), a, n, f, x, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{b}, Some{x}, e, g)))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Sl.Blocks.sel(bs), f), None{}, part.none(bs, f, e)) :
        Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), x)
      %K.app.assoc(Fl.Block, pre, bs, Fs.Parts.blocks(rest)) : Got(_, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x)
      next(g)

def parts.go(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, +a: F.T(Apart(pre, h)), +no: F.T(Bool.not(Fs.Parts.has(rest, h))), +nb: F.T(Fs.Blocks.are_of(bs, h, 0n)), +nr: F.T(Fs.Parts.are_named(rest)), +g: {Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), f) == Some{x} : Maybe<&2, Fl.Block>},
  next: @+no: F.T(Bool.not(Fs.Parts.has(rest, h))) -> @+nb: F.T(Fs.Blocks.are_of(bs, h, 0n)) -> @+nr: F.T(Fs.Parts.are_named(rest)) -> @e: {Fl.Block.find(Fs.Parts.blocks(rest), f) == Some{x} : Maybe<&2, Fl.Block>} -> Got(List.append(&2, Fl.Block, List.append(&2, Fl.Block, pre, bs), Fs.Parts.blocks(rest)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x)) ->
  Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Nt.Fun.find(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest))), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest))), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), F.fun.app(Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest)), f)) :
    Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), _, x)
  parts.or(Fl.Block.find(bs, f), bs, h, pre, rest, a, nb, f, x, {==}, (%F.block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g), e => next(no, nb, nr, e))

def parts.got(ps: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, fr: Free(pre, ps), +n: F.T(Fs.Parts.are_named(ps)), +g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(List.append(&2, Fl.Block, pre, Fs.Parts.blocks(ps)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x):
  match ps fr:
    case Nil{} _:
      K.none.some(Fl.Block, Got(List.append(&2, Fl.Block, pre, Nil{}), None{}, x), x, g)
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, +c}:
      parts.go(h, bs, rest, pre, f, x, a, named.no(h, bs, rest, n), named.of(h, bs, rest, n), named.rest(h, bs, rest, n), g, +no => +nb => +nr => e => parts.got(rest, List.append(&2, Fl.Block, pre, bs), f, x, free.app(rest, pre, bs, h, nb, no, c), nr, e))

# The functions of the program
# ----------------------------

# the program's own functions
def Own.funs(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)))

# what is found in the program is found with the runtime's functions first
def funs.find(+r: List<&2, Nt.Fun>, +a: List<&2, Nt.Fun>, +b: List<&2, Nt.Fun>, +f: Nt.Fn) ->
  {Nt.Fun.find(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, a), b), f) == Maybe.or(&2, Nt.Fun, Nt.Fun.find(r, f), Nt.Fun.find(List.append(&2, Nt.Fun, a, b), f)) : Maybe<&2, Nt.Fun>}:
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, a), b), List.append(&2, Nt.Fun, r, List.append(&2, Nt.Fun, a, b)), K.app.assoc(Nt.Fun, r, a, b)) :
    {Nt.Fun.find(_, f) == Maybe.or(&2, Nt.Fun, Nt.Fun.find(r, f), Nt.Fun.find(List.append(&2, Nt.Fun, a, b), f)) : Maybe<&2, Nt.Fun>}
  F.fun.app(r, List.append(&2, Nt.Fun, a, b), f)

# the start has the home of the runtime, so no block of it is Array.new
def st.open(st: List<&2, Fl.Block>, n: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()))) -> {Sl.Blocks.are_open(st) == False{} : Bool}:
  match st:
    case Nil{}:
      {==}
    case Con{Fl.Block{+g, +w, +m, +c}, +rest}:
      %Equal.sym(Nt.Fn, g, Nt.Fn.rt{Fs.Prog.start()}, Sam.fn.eq(g, Nt.Fn.rt{Fs.Prog.start()}, K.and.l(Fl.Block.is_at(Fl.Block{g, w, m, c}, Nt.Home.fn(Nt.Home.rt{}, Fs.Prog.start())), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+Fs.Prog.start()), n))) :
        {Sl.Blocks.are_open(Con{Fl.Block{_, w, m, c}, rest}) == False{} : Bool}
      {==}

# what is found is the function of the block
def Plain(m: Maybe<&2, Fl.Block>, n: Maybe<&2, Nt.Fun>) -> Data:
  match m n:
    case None{} None{}:
      Unit
    case Some{b} Some{g}:
      {g == Sl.Block.fun(b) : Nt.Fun}
    case _ _:
      Empty

def plain.if(hit: Bool, +b: Fl.Block, +m: Maybe<&2, Fl.Block>, +n: Maybe<&2, Nt.Fun>, c: Plain(m, n)) -> Plain(Fl.Block.find.if(hit, b, _ => m), Nt.Fun.find.if(hit, Sl.Block.fun(b), _ => n)):
  match hit:
    case True{}:
      {==}
    case False{}:
      c

def plain(bs: List<&2, Fl.Block>, +f: Nt.Fn) -> Plain(Fl.Block.find(bs, f), Nt.Fun.find(Sl.Blocks.each(bs), f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      %Equal.sym(Bool, Nt.Fun.is_at(Sl.Block.fun(b), f), Fl.Block.is_at(b, f), F.block.at(b, f)) : Plain(Fl.Block.find.if(Fl.Block.is_at(b, f), b, _ => Fl.Block.find(r, f)), Nt.Fun.find.if(_, Sl.Block.fun(b), _ => Nt.Fun.find(Sl.Blocks.each(r), f)))
      plain.if(Fl.Block.is_at(b, f), b, Fl.Block.find(r, f), Nt.Fun.find(Sl.Blocks.each(r), f), plain(r, f))

def st.rel(n: Maybe<&2, Nt.Fun>, +all: List<&2, Fl.Block>, +x: Fl.Block, r: Plain(Some{x}, n)) -> Got(all, n, x):
  match n:
    case None{}:
      Empty.absurd(Got(all, None{}, x), r)
    case Some{+g}:
      (g, ({==}, Inl{r}))

def st.got(+st: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, +n: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +e: {Fl.Block.find(st, f) == Some{x} : Maybe<&2, Fl.Block>}) -> Got(all, Nt.Fun.find(Sl.Blocks.sel(st), f), x):
  %Equal.sym(Bool, Sl.Blocks.are_open(st), False{}, st.open(st, n)) : Got(all, Nt.Fun.find(Sl.Funs.if(_, st), f), x)
  st.rel(Nt.Fun.find(Sl.Blocks.each(st), f), all, x, (%e : Plain(_, Nt.Fun.find(Sl.Blocks.each(st), f)); plain(st, f)))

# all blocks before the parts
def Pre(+st: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, F.Prog.rt(), st)

def pre.eq(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {List.append(&2, Fl.Block, Pre(st), Fs.Parts.blocks(ps)) == Fs.Prog.blocks(Fs.Prog{st, ps}) : List<&2, Fl.Block>}:
  {==}

# a home that is not the runtime's
def rt.apart(h: Nt.Home, no: F.T(t0(h))) -> F.T(Apart(F.Prog.rt(), h)):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff(F.T(Apart(F.Prog.rt(), Nt.Home.rt{})), no)

def pre.free(ps: List<&2, Fs.Part>, +st: List<&2, Fl.Block>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(ps))) -> Free(Pre(st), ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +no = named.rt(h, bs, rest, n)
      (apart.app(F.Prog.rt(), st, h, rt.apart(h, no), apart.of(st, Nt.Home.rt{}, Fs.Prog.start(), a, h, no)), pre.free(rest, st, a, named.rest(h, bs, rest, n)))

def own.or(m: Maybe<&2, Fl.Block>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(ps)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(st, f) == m : Maybe<&2, Fl.Block>},
  +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), x):
  match m:
    case Some{+b}:
      got.or(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x,
        st.got(st, Fs.Prog.blocks(Fs.Prog{st, ps}), f, x, a, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(st, f), Some{b}, Some{x}, e, g)))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Sl.Blocks.sel(st), f), None{}, part.none(st, f, e)) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), x)
      %pre.eq(st, ps) : Got(_, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x)
      parts.got(ps, Pre(st), f, x, pre.free(ps, st, a, n), n, g)

def own.got(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(ps)), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(F.Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Own.funs(st, ps), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Own.funs(st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), F.fun.app(Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), f)) :
    Got(Fs.Prog.blocks(Fs.Prog{st, ps}), _, x)
  own.or(Fl.Block.find(st, f), st, ps, a, n, f, x, {==}, (%F.block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g))

def found.if(m: Maybe<&2, Fl.Block>, +r: List<&2, Nt.Fun>, +allr: F.All.in(F.Prog.rt(), r), no: @+u: Nt.Fn -> @+h: F.T(F.Fn.is_own(u)) -> {Nt.Fun.find(r, u) == None{} : Maybe<&2, Nt.Fun>}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(ps)), +f: Nt.Fn, +x: Fl.Block,
  +e: {Fl.Block.find(F.Prog.rt(), f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, Nt.Fun.find(r, f), Nt.Fun.find(Own.funs(st, ps), f)), x):
  match m:
    case Some{+b}:
      got.or(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(r, f), Nt.Fun.find(Own.funs(st, ps), f), x,
        (Sl.Block.fun(x), (F.in.find(F.Prog.rt(), r, f, x, allr, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(F.Prog.rt(), f), Some{b}, Some{x}, e, g)), Inl{{==}})))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(r, f), None{}, no(f, F.own.found(st, ps, (a, n), f, x, g))) :
        Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Own.funs(st, ps), f)), x)
      own.got(st, ps, a, n, f, x, g)

def found.gen(+r: List<&2, Nt.Fun>, +allr: F.All.in(F.Prog.rt(), r), no: @+u: Nt.Fn -> @+h: F.T(F.Fn.is_own(u)) -> {Nt.Fun.find(r, u) == None{} : Maybe<&2, Nt.Fun>}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(ps)), +f: Nt.Fn, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.whole(r, st, ps), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(F.Prog.whole(r, st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(r, f), Nt.Fun.find(Own.funs(st, ps), f)), funs.find(r, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), f)) :
    Got(Fs.Prog.blocks(Fs.Prog{st, ps}), _, x)
  found.if(Fl.Block.find(F.Prog.rt(), f), r, allr, no, st, ps, a, n, f, x, {==},
    (%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>};
     %F.prog.blocks(st, ps) : {Fl.Block.find(_, f) == Some{x} : Maybe<&2, Fl.Block>}; g))

def found.whole(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), +f: Nt.Fn, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), f), x):
  (+a, +n) = named
  found.gen(Rt.Runtime.funs.of(y), F.rt.in(y), +u => +h => F.rt.none(u, y, h), st, ps, a, n, f, x, g)

def whole.eq(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {F.Prog.whole(Rt.Runtime.funs.of(y), st, ps) == F.Prog.funs(y, st, ps) : List<&2, Nt.Fun>}:
  K.heads.eq(Nt.Fun, F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), F.Prog.funs(y, st, ps), {==})

# FACT: the function of a block of the program is in the program
def found(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), +f: Nt.Fn, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.funs(y, st, ps), f), x):
  %whole.eq(y, st, ps) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(_, f), x)
  found.whole(y, st, ps, named, f, x, g)

# Jumps
# -----

def fast.takes(b: Fl.Block, +m: Nat, h: F.T(Fs.Block.takes(Some{b}, m))) -> F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(b)}, 1n+m))):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      F.gen.takes(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n, 1n+m, h)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      K.ff(F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(Fl.Block{f, Fl.Way.fun{d}, n, c})}, 1n+m))), h)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      K.ff(F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(Fl.Block{f, Fl.Way.exp{}, n, c})}, 1n+m))), h)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      K.ff(F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(Fl.Block{f, Fl.Way.frame{}, n, c})}, 1n+m))), h)

def got.takes(+all: List<&2, Fl.Block>, +r: Maybe<&2, Nt.Fun>, +x: Fl.Block, +m: Nat, g: Got(all, r, x), h: F.T(Fs.Block.takes(Some{x}, m))) -> F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(r, 1n+m))):
  match g:
    case Tuple{+w, Tuple{e, Inl{i}}}:
      %Equal.sym(Maybe<&2, Nt.Fun>, r, Some{w}, e) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, 1n+m)))
      %Equal.sym(Nt.Fun, w, Sl.Block.fun(x), i) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{_}, 1n+m)))
      F.block.takes(x, m, h)
    case Tuple{+w, Tuple{e, Inr{Tuple{_, Tuple{_, Tuple{_, i}}}}}}:
      %Equal.sym(Maybe<&2, Nt.Fun>, r, Some{w}, e) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, 1n+m)))
      %Equal.sym(Nt.Fun, w, Sl.Fun.fast(x), i) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{_}, 1n+m)))
      fast.takes(x, m, h)

def jump.if(b: Maybe<&2, Fl.Block>, +fs: List<&2, Nt.Fun>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +m: Nat, e: {Fl.Block.find(bs, f) == b : Maybe<&2, Fl.Block>}, h: F.T(Fs.Block.takes(b, m)),
  got: @+x: Fl.Block -> @+e: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Got(bs, Nt.Fun.find(fs, f), x)) -> F.T(Nt.Fun.is_in(fs, f, 1n+m)):
  match b:
    case Some{+x}:
      got.takes(bs, Nt.Fun.find(fs, f), x, m, got(x, e), h)
    case None{}:
      K.ff(F.T(Nt.Fun.is_in(fs, f, 1n+m)), h)

# LAW: a jump of a block names a function that takes its values and the frame
def jump.in(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), +f: Nt.Fn, +m: Nat,
  h: F.T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), m))) -> F.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), f, 1n+m)):
  jump.if(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), F.Prog.funs(y, st, ps), Fs.Prog.blocks(Fs.Prog{st, ps}), f, m, {==}, h, +x => +e => found(y, st, ps, named, f, x, e))

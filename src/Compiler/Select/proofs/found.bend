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
import ../../../Shared/proofs/split.bend as By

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

def made.at(+h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +g: Nt.Fun, +f: Nt.Fn, m: Ws.Made(h, all, b, g)) -> {Nt.Fun.is_at(g, f) == Fl.Block.is_at(b, f) : Bool}:
  match m:
    case Inl{e}:
      %Equal.sym(Nt.Fun, g, Sl.Block.fun(b), e) : {Nt.Fun.is_at(_, f) == Fl.Block.is_at(b, f) : Bool}
      F.block.at(b, f)
    case Inr{Tuple{_, e}}:
      %Equal.sym(Nt.Fun, g, Sl.Fun.fast(b), e) : {Nt.Fun.is_at(_, f) == Fl.Block.is_at(b, f) : Bool}
      {\{Fl.Block: +g2 => _ => +n => +c => (+env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})); F.gen.at(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), g2, 1n+n, f)); \{}} : @b2: Fl.Block -> {Nt.Fun.is_at(Sl.Fun.fast(b2), f) == Fl.Block.is_at(b2, f) : Bool}}(b)

# what is found in the functions of the blocks all, and in the blocks
def Rel(+h: Nt.Home, +all: List<&2, Fl.Block>, m: Maybe<&2, Fl.Block>, n: Maybe<&2, Nt.Fun>) -> Data:
  match m n:
    case None{} None{}:
      Unit
    case Some{b} Some{g}:
      Ws.Made(h, all, b, g)
    case _ _:
      Empty

def rel(bs: List<&2, Fl.Block>, fs: List<&2, Nt.Fun>, +h: Nt.Home, +all: List<&2, Fl.Block>, +f: Nt.Fn, e: Ws.Each(h, all, bs, fs)) -> Rel(h, all, Fl.Block.find(bs, f), Nt.Fun.find(fs, f)):
  match bs fs e:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+b, +r} Con{+g, +s} Tuple{+m, c}:
      %Equal.sym(Bool, Nt.Fun.is_at(g, f), Fl.Block.is_at(b, f), made.at(h, all, b, g, f, m)) : Rel(h, all, Fl.Block.find.if(Fl.Block.is_at(b, f), b, _ => Fl.Block.find(r, f)), Nt.Fun.find.if(_, g, _ => Nt.Fun.find(s, f)))
      By.bool(Fl.Block.is_at(b, f), hit => Rel(h, all, Fl.Block.find.if(hit, b, _ => Fl.Block.find(r, f)), Nt.Fun.find.if(hit, g, _ => Nt.Fun.find(s, f))), m, rel(r, s, h, all, f, c))
    case Nil{} Con{_, _} e0:
      Empty.absurd(Rel(h, all, Fl.Block.find(bs, f), Nt.Fun.find(fs, f)), e0)
    case Con{_, _} Nil{} e0:
      Empty.absurd(Rel(h, all, Fl.Block.find(bs, f), Nt.Fun.find(fs, f)), e0)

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

def find.none(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +a: F.T(Apart(bs, h))) -> {Fl.Block.find(bs, Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +one = Bool.not(Nt.Home.is_eq(h, Fn.home(F.Name.of(b))))
      %Equal.sym(Bool, Fl.Block.is_at(b, Nt.Home.fn(h, u)), False{}, By.bool.of(Fl.Block.is_at(b, Nt.Home.fn(h, u)), z => {z == False{} : Bool}, +e => (+q = F.at.name(b, Nt.Home.fn(h, u), e); +n1 = {(%q : F.T(Bool.not(Nt.Home.is_eq(h, Fn.home(_)))); K.and.l(one, Apart(rest, h), a)) : F.T(Bool.not(Nt.Home.is_eq(h, Fn.home(Nt.Home.fn(h, u)))))}; +n2 = {(%home.fn(h, u) : F.T(Bool.not(Nt.Home.is_eq(h, _))); n1) : F.T(Bool.not(Nt.Home.is_eq(h, h)))}; +n3 = {(%Sam.home.refl(h) : F.T(Bool.not(_)); n2) : F.T(Bool.not(True{}))}; K.ff({True{} == False{} : Bool}, n3)), +e => {==})) : {Fl.Block.find.if(_, b, _ => Fl.Block.find(rest, Nt.Home.fn(h, u))) == None{} : Maybe<&2, Fl.Block>}
      find.none(rest, h, u, K.and.r(one, Apart(rest, h), a))

# two numbers of one home
def num.no(z: Bool, +h: Nt.Home, +u: Nat, +w: Nat, e: {Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, w)) == z : Bool}, +lt: {Nat.is_eq(u, w) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +q = Equal.cong(Nt.Fn, Nat, f => Fn.num(f), Nt.Home.fn(h, u), Nt.Home.fn(h, w), F.fn.eq(Nt.Home.fn(h, u), Nt.Home.fn(h, w), e))
      +q2 = Equal.trans(Nat, u, Fn.num(Nt.Home.fn(h, u)), w, Equal.sym(Nat, Fn.num(Nt.Home.fn(h, u)), u, num.fn(h, u)), Equal.trans(Nat, Fn.num(Nt.Home.fn(h, u)), Fn.num(Nt.Home.fn(h, w)), w, q, num.fn(h, w)))
      +n1 = {(%q2 : {Nat.is_eq(_, w) == False{} : Bool}; lt) : {Nat.is_eq(w, w) == False{} : Bool}}
      Equal.trans(Bool, z, Nat.is_eq(w, w), False{}, Equal.sym(Bool, Nat.is_eq(w, w), z, K.eq.refl(w)), n1)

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
      K.none.some(Fl.Block, Placed(bs, Nt.Home.fn(h, Nat.add(u0, v)), x), x, e)
    case Con{+b, +rest} 0n:
      +at = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), n)
      %K.some.inj(Fl.Block, b, x, e) : Placed(bs, Nt.Home.fn(h, v), _)
      (F.at.name(b, Nt.Home.fn(h, v), at), (%Equal.sym(Bool, Fl.Block.is_at(b, Nt.Home.fn(h, v)), True{}, at) : {Fl.Block.find.if(_, b, _ => Fl.Block.find(rest, Nt.Home.fn(h, v))) == Some{b} : Maybe<&2, Fl.Block>}; {==}))
    case Con{+b, +rest} 1n+(+w):
      +at = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), n)
      +f = Nt.Home.fn(h, 1n+Nat.add(w, v))
      +name = F.at.name(b, Nt.Home.fn(h, v), at)
      +both = {(%K.add.succ(w, v) : Placed(rest, Nt.Home.fn(h, _), x); placed(rest, h, 1n+v, w, x, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), n), e)) : Placed(rest, f, x)}
      +no = {(%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(h, v), name) : {Nt.Fn.is_eq(_, f) == False{} : Bool}; num.no(Nt.Fn.is_eq(Nt.Home.fn(h, v), f), h, v, 1n+Nat.add(w, v), {==}, K.lt.ne(v, 1n+Nat.add(w, v), far(w, v)))) : {Nt.Fn.is_eq(F.Name.of(b), f) == False{} : Bool}}
      (K.p2.fst({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(rest, f) == Some{x} : Maybe<&2, Fl.Block>}, both), (%Equal.sym(Bool, Fl.Block.is_at(b, f), False{}, Equal.trans(Bool, Fl.Block.is_at(b, f), Nt.Fn.is_eq(F.Name.of(b), f), False{}, {\{Fl.Block: _ => _ => _ => _ => {==}; \{}} : @b2: Fl.Block -> {Fl.Block.is_at(b2, f) == Nt.Fn.is_eq(F.Name.of(b2), f) : Bool}}(b), no)) : {Fl.Block.find.if(_, b, _ => Fl.Block.find(rest, f)) == Some{x} : Maybe<&2, Fl.Block>}; K.p2.snd({F.Name.of(x) == f : Nt.Fn}, {Fl.Block.find(rest, f) == Some{x} : Maybe<&2, Fl.Block>}, both)))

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
    Equal.trans(Maybe<&2, Fl.Block>, Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(rest, f)), Fl.Block.find(rest, f), Some{x}, (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(pre, f), None{}, find.none(pre, h, u, a)) : {Maybe.or(&2, Fl.Block, _, Fl.Block.find(rest, f)) == Fl.Block.find(rest, f) : Maybe<&2, Fl.Block>}; {==}),
      Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f)), Some{x}, F.block.app(bs, post, f), or.some(Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f), x, e2))))

def rel.home(+bs: List<&2, Fl.Block>, +h: Nt.Home, +f: Nt.Fn, +e: {Sl.Blocks.home(bs) == h : Nt.Home}) -> Rel(h, bs, Fl.Block.find(bs, f), Nt.Fun.find(Sl.Blocks.sel(bs), f)):
  %e : Rel(_, bs, Fl.Block.find(bs, f), Nt.Fun.find(Sl.Blocks.sel(bs), f))
  rel(bs, Sl.Blocks.sel(bs), Sl.Blocks.home(bs), bs, f, Ws.funs.are(bs))

def part.got(+bs: List<&2, Fl.Block>, +h: Nt.Home, +pre: List<&2, Fl.Block>, +post: List<&2, Fl.Block>, +a: F.T(Apart(pre, h)), +n: F.T(Fs.Blocks.are_of(bs, h, 0n)), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), Nt.Fun.find(Sl.Blocks.sel(bs), f), x):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), Nt.Fun.find(Sl.Blocks.sel(bs), f), x), x, e)
    case Con{+b, +rest}:
      +eh = {\{Fl.Block: +g2 => +w => +m => +c => \{Nt.Home.def: +s => +k => +n3 => (%Equal.sym(Nt.Fn, g2, Nt.Fn.def{s, k, 0n}, F.fn.eq(g2, Nt.Fn.def{s, k, 0n}, n3)) : {Sl.Blocks.home(Con{Fl.Block{_, w, m, c}, rest}) == Nt.Home.def{s, k} : Nt.Home}; {==}); \{Nt.Home.rt: +n3 => (%Equal.sym(Nt.Fn, g2, Nt.Fn.rt{0n}, F.fn.eq(g2, Nt.Fn.rt{0n}, n3)) : {Sl.Blocks.home(Con{Fl.Block{_, w, m, c}, rest}) == Nt.Home.rt{} : Nt.Home}; {==}); \{}}}; \{}} : @b2: Fl.Block -> @h2: Nt.Home -> @+n3: F.T(Fl.Block.is_at(b2, Nt.Home.fn(h2, 0n))) -> {Sl.Blocks.home(Con{b2, rest}) == h2 : Nt.Home}}(b, h, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 0n)), Fs.Blocks.are_of(rest, h, 1n), n))
      By.maybe(Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), n2 => @r: Rel(h, bs, Some{x}, n2) -> Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), n2, x), r => Empty.absurd(Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), None{}, x), r), +g => r => (g, ({==}, {\{Inl: +w2156 => Inl{w2156}; \{Inr: \{Tuple: \{Tuple: +fn => \{Tuple: +u => \{Tuple: +v => \{Tuple: hs => eb => eg => Inr{(Ws.New{h, fn, u, v}, ({\{Tuple: g0 => g1 => (in.all(h, pre, bs, post, u, Ws.First(Ws.New{h, fn, u, v}), a, n, g0), in.all(h, pre, bs, post, v, Ws.Second(Ws.New{h, fn, u, v}), a, n, g1)); \{}} : @g22: Ws.Has(Ws.New{h, fn, u, v}, bs) -> Blks(Ws.New{h, fn, u, v}, List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)))}(hs), (eb, eg)))}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @m2: Ws.Made(h, bs, x, g) -> Fun.of(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, post)), x, g)}(r))))((%e : Rel(h, bs, _, Nt.Fun.find(Sl.Blocks.sel(bs), f)); rel.home(bs, h, f, eh)))

def part.none(+bs: List<&2, Fl.Block>, +f: Nt.Fn, e: {Fl.Block.find(bs, f) == None{} : Maybe<&2, Fl.Block>}) -> {Nt.Fun.find(Sl.Blocks.sel(bs), f) == None{} : Maybe<&2, Nt.Fun>}:
  +h = Sl.Blocks.home(bs)
  {\{None: r2 => {==}; \{Some: +w2157 => r2 => Empty.absurd({Some{w2157} == None{} : Maybe<&2, Nt.Fun>}, r2); \{}}} : @n2: Maybe<&2, Nt.Fun> -> @r2: Rel(h, bs, None{}, n2) -> {n2 == None{} : Maybe<&2, Nt.Fun>}}(Nt.Fun.find(Sl.Blocks.sel(bs), f), (%e : Rel(h, bs, _, Nt.Fun.find(Sl.Blocks.sel(bs), f)); rel.home(bs, h, f, {==})))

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

def free.app(ps: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +g: Nt.Home, +n: F.T(Fs.Blocks.are_of(bs, g, 0n)), +no: F.T(Bool.not(Fs.Parts.has(ps, g))), fr: Free(pre, ps)) -> Free(List.append(&2, Fl.Block, pre, bs), ps):
  match ps fr:
    case Nil{} _:
      Unit{}
    case Con{Fs.Part{+h, _}, +rest} Tuple{a, c}:
      (apart.app(pre, bs, h, a, apart.of(bs, g, 0n, n, h, By.bool(Nt.Home.is_eq(h, g), a2 => @h2: F.T(Bool.not(Bool.or(a2, Fs.Parts.has(rest, g)))) -> F.T(Bool.not(a2)), h2 => h2, h2 => {==})(no))), free.app(rest, pre, bs, g, n, By.bool(Nt.Home.is_eq(h, g), a3 => @h3: F.T(Bool.not(Bool.or(a3, Fs.Parts.has(rest, g)))) -> F.T(Bool.not(Fs.Parts.has(rest, g))), h3 => K.ff(F.T(Bool.not(Fs.Parts.has(rest, g))), h3), h3 => h3)(no), c))

# what a name says of the first part
def t0(h: Nt.Home) -> Bool:
  Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))

def named.rest(+h: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, n: F.T(Fs.Parts.are_named(Con{Fs.Part{h, bs}, rest}))) -> F.T(Fs.Parts.are_named(rest)):
  K.and.r(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)

def parts.got(ps: List<&2, Fs.Part>, +pre: List<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, fr: Free(pre, ps), +n: F.T(Fs.Parts.are_named(ps)), +g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Got(List.append(&2, Fl.Block, pre, Fs.Parts.blocks(ps)), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x):
  match ps fr:
    case Nil{} _:
      K.none.some(Fl.Block, Got(List.append(&2, Fl.Block, pre, ps), None{}, x), x, g)
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest))), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), F.fun.app(Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest)), f)) : Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), _, x)
      By.maybe.of(Fl.Block, Fl.Block.find(bs, f), m => @+g2: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(rest), f)) == Some{x} : Maybe<&2, Fl.Block>} -> Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), x), +e2 => +g2 => (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Sl.Blocks.sel(bs), f), None{}, part.none(bs, f, e2)) : Got(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f)), x); %K.app.assoc(Fl.Block, pre, bs, Fs.Parts.blocks(rest)) : Got(_, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x); parts.got(rest, List.append(&2, Fl.Block, pre, bs), f, x, free.app(rest, pre, bs, h, K.and.r(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)), K.and.r(t0(h), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n))), c), named.rest(h, bs, rest, n), g2)), +b => +e2 => +g2 => got.or(List.append(&2, Fl.Block, pre, List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))), Nt.Fun.find(Sl.Blocks.sel(bs), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(rest)), f), x, part.got(bs, h, pre, Fs.Parts.blocks(rest), a, K.and.r(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)), f, x, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{b}, Some{x}, e2, g2))))((%F.block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g))

# The functions of the program
# ----------------------------

# the program's own functions
def Own.funs(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)))

# what is found is the function of the block
def Plain(m: Maybe<&2, Fl.Block>, n: Maybe<&2, Nt.Fun>) -> Data:
  match m n:
    case None{} None{}:
      Unit
    case Some{b} Some{g}:
      {g == Sl.Block.fun(b) : Nt.Fun}
    case _ _:
      Empty

def plain(bs: List<&2, Fl.Block>, +f: Nt.Fn) -> Plain(Fl.Block.find(bs, f), Nt.Fun.find(Sl.Blocks.each(bs), f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      %Equal.sym(Bool, Nt.Fun.is_at(Sl.Block.fun(b), f), Fl.Block.is_at(b, f), F.block.at(b, f)) : Plain(Fl.Block.find.if(Fl.Block.is_at(b, f), b, _ => Fl.Block.find(r, f)), Nt.Fun.find.if(_, Sl.Block.fun(b), _ => Nt.Fun.find(Sl.Blocks.each(r), f)))
      By.bool(Fl.Block.is_at(b, f), hit => Plain(Fl.Block.find.if(hit, b, _ => Fl.Block.find(r, f)), Nt.Fun.find.if(hit, Sl.Block.fun(b), _ => Nt.Fun.find(Sl.Blocks.each(r), f))), {==}, plain(r, f))

# all blocks before the parts
def Pre(+st: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, F.Prog.rt(), st)

def pre.free(ps: List<&2, Fs.Part>, +st: List<&2, Fl.Block>, +a: F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(ps))) -> Free(Pre(st), ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +no = K.and.l(t0(h), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)), Fs.Blocks.are_of(bs, h, 0n), K.and.l(t0(h) && Bool.not(Fs.Parts.has(rest, h)) && Fs.Blocks.are_of(bs, h, 0n), Fs.Parts.are_named(rest), n)))
      (apart.app(F.Prog.rt(), st, h, {\{Nt.Home.def: _ => _ => no2 => {==}; \{Nt.Home.rt: no2 => K.ff(F.T(Apart(F.Prog.rt(), Nt.Home.rt{})), no2); \{}}} : @h2: Nt.Home -> @no2: F.T(t0(h2)) -> F.T(Apart(F.Prog.rt(), h2))}(h, no), apart.of(st, Nt.Home.rt{}, Fs.Prog.start(), a, h, no)), pre.free(rest, st, a, named.rest(h, bs, rest, n)))

def whole.eq(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {F.Prog.whole(Rt.Runtime.funs.of(y), st, ps) == F.Prog.funs(y, st, ps) : List<&2, Nt.Fun>}:
  K.heads.eq(Nt.Fun, F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), F.Prog.funs(y, st, ps), {==})

# FACT: the function of a block of the program is in the program
def found(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), +f: Nt.Fn, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.funs(y, st, ps), f), x):
  %whole.eq(y, st, ps) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(_, f), x)
  {\{Tuple: +a => +n => (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rt.Runtime.funs.of(y), f), Nt.Fun.find(Own.funs(st, ps), f)), (%Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Raw.Parts.sel(ps))), List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)))), K.app.assoc(Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)))) : {Nt.Fun.find(_, f) == Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rt.Runtime.funs.of(y), f), Nt.Fun.find(List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps))), f)) : Maybe<&2, Nt.Fun>}; F.fun.app(Rt.Runtime.funs.of(y), List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps))), f))) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), _, x); By.maybe.of(Fl.Block, Fl.Block.find(F.Prog.rt(), f), m => @+g2: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>} -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rt.Runtime.funs.of(y), f), Nt.Fun.find(Own.funs(st, ps), f)), x), +e => +g2 => (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Rt.Runtime.funs.of(y), f), None{}, F.rt.none(f, y, F.own.found(st, ps, (a, n), f, x, g2))) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Own.funs(st, ps), f)), x); (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Own.funs(st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), F.fun.app(Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), f)) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), _, x); By.maybe.of(Fl.Block, Fl.Block.find(st, f), m3 => @+g23: {Maybe.or(&2, Fl.Block, m3, Fl.Block.find(Fs.Parts.blocks(ps), f)) == Some{x} : Maybe<&2, Fl.Block>} -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), x), +e2 => +g23 => (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Sl.Blocks.sel(st), f), None{}, part.none(st, f, e2)) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f)), x); %{{==} : {List.append(&2, Fl.Block, Pre(st), Fs.Parts.blocks(ps)) == Fs.Prog.blocks(Fs.Prog{st, ps}) : List<&2, Fl.Block>}} : Got(_, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x); parts.got(ps, Pre(st), f, x, pre.free(ps, st, a, n), n, g23)), +b2 => +e2 => +g23 => got.or(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Sl.Blocks.sel(st), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(ps)), f), x, (%Equal.sym(Bool, Sl.Blocks.are_open(st), False{}, {\{Nil: n3 => {==}; \{Con: \{Fl.Block: +g22 => +w => +m2 => +c => +rest => n3 => (%Equal.sym(Nt.Fn, g22, Nt.Fn.rt{Fs.Prog.start()}, F.fn.eq(g22, Nt.Fn.rt{Fs.Prog.start()}, K.and.l(Fl.Block.is_at(Fl.Block{g22, w, m2, c}, Nt.Home.fn(Nt.Home.rt{}, Fs.Prog.start())), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+Fs.Prog.start()), n3))) : {Sl.Blocks.are_open(Con{Fl.Block{_, w, m2, c}, rest}) == False{} : Bool}; {==}); \{}}; \{}}} : @st2: List<&2, Fl.Block> -> @n3: F.T(Fs.Blocks.are_of(st2, Nt.Home.rt{}, Fs.Prog.start())) -> {Sl.Blocks.are_open(st2) == False{} : Bool}}(st, a)) : Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Sl.Funs.if(_, st), f), x); By.maybe(Nt.Fun, Nt.Fun.find(Sl.Blocks.each(st), f), n2 => @r2: Plain(Some{x}, n2) -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), n2, x), r2 => Empty.absurd(Got(Fs.Prog.blocks(Fs.Prog{st, ps}), None{}, x), r2), +g3 => r2 => (g3, ({==}, Inl{r2})))((%Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(st, f), Some{b2}, Some{x}, e2, g23) : Plain(_, Nt.Fun.find(Sl.Blocks.each(st), f)); plain(st, f))))))((%F.block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g2)))), +b => +e => +g2 => got.or(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(Rt.Runtime.funs.of(y), f), Nt.Fun.find(Own.funs(st, ps), f), x, (Sl.Block.fun(x), (F.in.find(F.Prog.rt(), Rt.Runtime.funs.of(y), f, x, F.rt.in(y), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(F.Prog.rt(), f), Some{b}, Some{x}, e, g2)), Inl{{==}}))))((%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; %F.prog.blocks(st, ps) : {Fl.Block.find(_, f) == Some{x} : Maybe<&2, Fl.Block>}; g))); \{}} : @named2: F.Named(st, ps) -> Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), f), x)}(named)

# Jumps
# -----

def fast.takes(b: Fl.Block, +m: Nat, h: F.T(Fs.Block.takes(Some{b}, m))) -> F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(b)}, 1n+m))):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      F.gen.takes(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n, 1n+m, h)
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      K.ff(F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(b)}, 1n+m))), h)
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      K.ff(F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(b)}, 1n+m))), h)
    case Fl.Block{_, Fl.Way.frame{}, _, _}:
      K.ff(F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.fast(b)}, 1n+m))), h)

def jump.if(b: Maybe<&2, Fl.Block>, +fs: List<&2, Nt.Fun>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +m: Nat, e: {Fl.Block.find(bs, f) == b : Maybe<&2, Fl.Block>}, h: F.T(Fs.Block.takes(b, m)),
  got: @+x: Fl.Block -> @+e: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Got(bs, Nt.Fun.find(fs, f), x)) -> F.T(Nt.Fun.is_in(fs, f, 1n+m)):
  match b:
    case Some{+x}:
      {\{Tuple: +w => \{Tuple: e2 => \{Inl: i => (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{w}, e2) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, 1n+m))); %Equal.sym(Nt.Fun, w, Sl.Block.fun(x), i) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{_}, 1n+m))); F.block.takes(x, m, h)); \{Inr: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => i => (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{w}, e2) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, 1n+m))); %Equal.sym(Nt.Fun, w, Sl.Fun.fast(x), i) : F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{_}, 1n+m))); fast.takes(x, m, h)); \{}}; \{}}; \{}}; \{}}}; \{}}; \{}} : @g2: Got(bs, Nt.Fun.find(fs, f), x) -> F.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find(fs, f), 1n+m)))}(got(x, e))
    case None{}:
      K.ff(F.T(Nt.Fun.is_in(fs, f, 1n+m)), h)

# LAW: a jump of a block names a function that takes its values and the frame
def jump.in(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), +f: Nt.Fn, +m: Nat,
  h: F.T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), m))) -> F.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), f, 1n+m)):
  jump.if(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), F.Prog.funs(y, st, ps), Fs.Prog.blocks(Fs.Prog{st, ps}), f, m, {==}, h, +x => +e => found(y, st, ps, named, f, x, e))

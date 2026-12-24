# Build: each function takes few words
# ====================================
#
# A block of a program takes at most 23 values, or one value and what it captured. So the
# number of its function type is small.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/proofs/object.bend as Oj
import ./walk_bare.bend as B
import ./status_objs.bend as So
import ../../Select/proofs/walks.bend as Ws

# Functions
# ---------

def Low(t: U32) -> Data:
  {U32.is_lt(t, 32768) == True{} : Bool}

def Type.of(b: Em.Body) -> U32:
  match b:
    case Em.Body{t, _, _}:
      t

def Words(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, n, _}:
      n

def body.type(r: Em.Seen, +t: U32, +n: U32, +c: Nt.Ins) -> {Type.of(Em.Fun.body(r, t, n, c)) == t : U32}:
  match r:
    case Em.Seen{_, False{}}:
      {==}
    case Em.Seen{_, True{}}:
      {==}

def put.type(f: Nt.Fun) -> {Type.of(Em.Fun.put(f)) == Em.Type.words(Words(f)) : U32}:
  match f:
    case Nt.Fun{_, +n, +c}:
      body.type(Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), Em.Type.words(n), U32.from_nat(n), c)

def gen.words(g: Sl.Gen, -f: Nt.Fn, +n: Nat) -> {Words(Sl.Gen.fun(g, f, n)) == n : Nat}:
  match g:
    case Sl.Gen{_, 0n}:
      {==}
    case Sl.Gen{_, 1n+_}:
      {==}

def two.words(+a: Nat, -b: Nat, e: {b == a : Nat}, h: Low(Em.Type.words(a))) -> Low(Em.Type.words(b)):
  %Equal.sym(Nat, b, a, e) : Low(Em.Type.words(_))
  h

# a function that takes at most 24 words
def run.low(n: Nat, h: {Nat.is_le(n, 23n) == True{} : Bool}) -> Low(Em.Type.words(1n+n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+_:
      K.ff(Low(Em.Type.words(1n+n)), h)

def dead.low(d: Bool) -> Low(Em.Type.words(Sl.Fun.words(d))):
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

def block.words(b: Fl.Block, h: {B.Block.is_bare(b) == True{} : Bool}) -> Low(Em.Type.words(Words(Sl.Block.fun(b)))):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      two.words(1n+n, Words(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})), gen.words(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n), run.low(n, K.and.l(Nat.is_le(n, 23n), B.Code.is_bare(c), h)))
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      +m = Sl.Fun.words(d)
      two.words(m, Words(Sl.Block.fun(Fl.Block{f, Fl.Way.fun{d}, n, c})), gen.words(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, m), f, m), dead.low(d))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      two.words(2n, Words(Sl.Block.fun(Fl.Block{f, Fl.Way.exp{}, n, c})), gen.words(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n), {==})
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      two.words(2n, Words(Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c})), gen.words(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n), {==})

def body.low(b: Em.Body, +rest: List<&2, Em.Body>, h: Low(Type.of(b)), g: {So.Funs.low(rest, 32768) == True{} : Bool}) -> {So.Funs.low(Con{b, rest}, 32768) == True{} : Bool}:
  match b:
    case Em.Body{+t, _, _}:
      K.and.i(U32.is_lt(t, 32768), So.Funs.low(rest, 32768), h, g)

def Block.values(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, n, _}:
      n

def gen.low(+n: Nat, +t: Sl.Walk, b: Fl.Block, e: {Block.values(b) == n : Nat}, h: {Nat.is_le(n, 23n) == True{} : Bool}) -> Low(Em.Type.words(Words(Sl.Fun.fast(t, b)))):
  match b:
    case Fl.Block{+f, +w, +m, +c}:
      +env = Sl.Env.of(Sl.Exp.locs(m, 0n, Nil{}))
      two.words(1n+n, Words(Sl.Fun.fast(t, Fl.Block{f, w, m, c})), Equal.trans(Nat, Words(Sl.Fun.fast(t, Fl.Block{f, w, m, c})), 1n+m, 1n+n,
        gen.words(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{m}, 1n+m), Sl.Code.gen(c, env, Nt.Exp.loc{m}, Nat.add(Sl.Walk.binds(t), 1n+m)), i => j => Sl.Walk.fast(t, i, j)), f, 1n+m),
        Equal.cong(Nat, Nat, k => 1n+k, m, n, e)), run.low(n, h))

def fast.words(t: Sl.Walk, +h: Nt.Home) -> Low(Em.Type.words(Words(Sl.Fun.fast(t, Ws.Start(t, h))))):
  match t:
    case Sl.Walk.size{}:
      gen.low(2n, Sl.Walk.size{}, Ws.Start(Sl.Walk.size{}, h), {==}, {==})
    case Sl.Walk.get{}:
      gen.low(5n, Sl.Walk.get{}, Ws.Start(Sl.Walk.get{}, h), {==}, {==})
    case Sl.Walk.set{}:
      gen.low(6n, Sl.Walk.set{}, Ws.Start(Sl.Walk.set{}, h), {==}, {==})
    case Sl.Walk.new{}:
      gen.low(3n, Sl.Walk.new{}, Ws.Start(Sl.Walk.new{}, h), {==}, {==})
    case Sl.Walk.none{}:
      gen.low(0n, Sl.Walk.none{}, Ws.Start(Sl.Walk.none{}, h), {==}, {==})

def made.low(+t: Sl.Walk, +h: Nt.Home, +b: Fl.Block, -all: List<&2, Fl.Block>, -f: Nt.Fun, m: Ws.Made(t, h, all, b, f), g: {B.Block.is_bare(b) == True{} : Bool}) -> Low(Em.Type.words(Words(f))):
  match m:
    case Inl{e}:
      %Equal.sym(Nt.Fun, f, Sl.Block.fun(b), e) : Low(Em.Type.words(Words(_)))
      block.words(b, g)
    case Inr{(_, (q, e))}:
      %Equal.sym(Nt.Fun, f, Sl.Fun.fast(t, b), e) : Low(Em.Type.words(Words(_)))
      %Equal.sym(Fl.Block, b, Ws.Start(t, h), q) : Low(Em.Type.words(Words(Sl.Fun.fast(t, _))))
      fast.words(t, h)

def each.low(bs: List<&2, Fl.Block>, fs: List<&2, Nt.Fun>, +t: Sl.Walk, +h: Nt.Home, -all: List<&2, Fl.Block>, m: Ws.Each(t, h, all, bs, fs), +g: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(fs), 32768) == True{} : Bool}:
  match bs fs:
    case Nil{} Nil{}:
      {==}
    case Con{+b, +r} Con{+f, +q}:
      (x, y) = m
      body.low(Em.Fun.put(f), Oj.Funs.put(q), (%Equal.sym(U32, Type.of(Em.Fun.put(f)), Em.Type.words(Words(f)), put.type(f)) : Low(_); made.low(t, h, b, all, f, x, K.and.l(B.Block.is_bare(b), B.Blocks.are_bare(r), g))),
        each.low(r, q, t, h, all, y, K.and.r(B.Block.is_bare(b), B.Blocks.are_bare(r), g)))
    case Nil{} Con{+f, +q}:
      Empty.absurd({So.Funs.low(Oj.Funs.put(Con{f, q}), 32768) == True{} : Bool}, m)
    case Con{+b, +r} Nil{}:
      Empty.absurd({So.Funs.low(Oj.Funs.put(Nil{}), 32768) == True{} : Bool}, m)

def funs.low(+bs: List<&2, Fl.Block>, +h: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Home.funs(bs)), 32768) == True{} : Bool}:
  each.low(bs, Sl.Home.funs(bs), Sl.Home.walk(Sl.Blocks.home(bs)), Sl.Blocks.home(bs), bs, Ws.funs.are(bs), h)

# FACT: an object of bare blocks
def obj.low(+bs: List<&2, Fl.Block>, h: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Bodies.low(Oj.Obj.bs(Ob.Obj.of(Sl.Home.funs(bs))), 32768) == True{} : Bool}:
  %Equal.sym(Ob.Obj, Ob.Obj.funs(Sl.Home.funs(bs), Ob.Obj.empty()), Oj.adds(Oj.Funs.put(Sl.Home.funs(bs)), Ob.Obj.empty()), Oj.funs(Sl.Home.funs(bs), Ob.Obj.empty())) : {So.Bodies.low(Oj.Obj.bs(_), 32768) == True{} : Bool}
  So.adds.low(Oj.Funs.put(Sl.Home.funs(bs)), Ob.Obj.empty(), 32768, funs.low(bs, h), {==})

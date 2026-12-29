# Build: each function takes few words
# ====================================
#
# A block of a program takes at most 39 values, or one value and what it captured. So the
# number of its function type is small.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/proofs/object.bend as Oj
import ../../../../Compiler/Build/proofs/walk_bare.bend as B
import ./status_objs.bend as So
import ../../../../Compiler/Build/proofs/join_names.bend as Jn
import ../../Link/proofs/bodies.bend as Bo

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

def put.type(f: Nt.Fun) -> {Type.of(Em.Fun.put(f)) == Em.Type.words(Words(f)) : U32}:
  match f:
    case Nt.Fun{+f0, +n, +c}:
      %Equal.sym(Em.Body, Em.Fun.put(Nt.Fun{f0, n, c}), Bo.Shape(Bo.IsLoop(f0, n, c), Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), f0, n, U32.from_nat(n), c), Bo.shape(f0, n, c)) : {Type.of(_) == Em.Type.words(n) : U32}
      {==}

def gen.words(g: Sl.Gen, -f: Nt.Fn, +n: Nat) -> {Words(Sl.Gen.fun(g, f, n)) == n : Nat}:
  match g:
    case Sl.Gen{_, 0n}:
      {==}
    case Sl.Gen{_, 1n+_}:
      {==}

def two.words(+a: Nat, -b: Nat, e: {b == a : Nat}, h: Low(Em.Type.words(a))) -> Low(Em.Type.words(b)):
  %Equal.sym(Nat, b, a, e) : Low(Em.Type.words(_))
  h

# a function that takes at most 40 words
def run.low(n: Nat, h: {Nat.is_le(n, 39n) == True{} : Bool}) -> Low(Em.Type.words(1n+n)):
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
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n:
      {==}
    case 34n:
      {==}
    case 35n:
      {==}
    case 36n:
      {==}
    case 37n:
      {==}
    case 38n:
      {==}
    case 39n:
      {==}
    case 40n+_:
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
      two.words(1n+n, Words(Sl.Block.fun(Fl.Block{f, Fl.Way.run{}, n, c})), gen.words(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n), run.low(n, K.and.l(Nat.is_le(n, 39n), B.Code.is_bare(c), h)))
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

def three.low(n: Nat, h: {Nat.is_eq(n, 3n) == True{} : Bool}) -> {Nat.is_le(n, 23n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+p:
      K.ff({Nat.is_le(4n+p, 23n) == True{} : Bool}, h)

def fast.low(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, h: {Nat.is_le(n, 23n) == True{} : Bool}) -> Low(Em.Type.words(Words(Sl.Fun.fast(Fl.Block{f, w, n, c})))):
  +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
  two.words(1n+n, Words(Sl.Fun.fast(Fl.Block{f, w, n, c})),
    gen.words(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n), run.low(n, K.le.trans(n, 23n, 39n, h, {==})))

# only Array.new, of 3 values, has a function that is not that of its block
def made.low(q: Bool, t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, e: {Sl.Walk.is(t, h, all, b) == q : Bool}, g: {B.Block.is_bare(b) == True{} : Bool}) -> Low(Em.Type.words(Words(Sl.Fun.walk(Sl.Walk.if(q, t), b)))):
  match q t b:
    case False{} _ b0:
      block.words(b0, g)
    case True{} Sl.Walk.size{_, _} b0:
      block.words(b0, g)
    case True{} Sl.Walk.get{_, _} b0:
      block.words(b0, g)
    case True{} Sl.Walk.set{_, _} b0:
      block.words(b0, g)
    case True{} Sl.Walk.none{} b0:
      block.words(b0, g)
    case True{} Sl.Walk.new{+u, +v} Fl.Block{+f, +w, +n, +c}:
      +sm = Sl.Code.same(c, Sl.Code.new(f, Nt.Home.fn(h, u)))
      +wy = Fl.Way.is_eq(w, Fl.Way.run{})
      +x = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}})
      +y = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})
      fast.low(f, w, n, c, three.low(n, K.and.l(Nat.is_eq(n, 3n), sm, K.and.r(wy, Nat.is_eq(n, 3n) && sm, K.and.r(Nt.Fn.is_eq(f, f), wy && (Nat.is_eq(n, 3n) && sm), K.and.l(Nt.Fn.is_eq(f, f) && (wy && (Nat.is_eq(n, 3n) && sm)), x && y, e))))))

def of.low(+h: Nt.Home, +all: List<&2, Fl.Block>, b: Fl.Block, g: {B.Block.is_bare(b) == True{} : Bool}) -> Low(Em.Type.words(Words(Sl.Fun.walk(Sl.Walk.of(h, all, b), b)))):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +t = Sl.Walk.guess(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), all)
      made.low(Sl.Walk.is(t, h, all, Fl.Block{f, w, n, c}), t, h, all, Fl.Block{f, w, n, c}, {==}, g)

def put.low(+f: Nt.Fun, h: Low(Em.Type.words(Words(f)))) -> Low(Type.of(Em.Fun.put(f))):
  %Equal.sym(U32, Type.of(Em.Fun.put(f)), Em.Type.words(Words(f)), put.type(f)) : Low(_)
  h

def walk.low(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +g: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Funs.walk(bs, h, all)), 32768) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +f = Sl.Fun.walk(Sl.Walk.of(h, all, b), b)
      body.low(Em.Fun.put(f), Oj.Funs.put(Sl.Funs.walk(r, h, all)), put.low(f, of.low(h, all, b, K.and.l(B.Block.is_bare(b), B.Blocks.are_bare(r), g))), walk.low(r, h, all, K.and.r(B.Block.is_bare(b), B.Blocks.are_bare(r), g)))

def each.low(bs: List<&2, Fl.Block>, +g: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Blocks.each(bs)), 32768) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +f = Sl.Block.fun(b)
      body.low(Em.Fun.put(f), Oj.Funs.put(Sl.Blocks.each(r)), put.low(f, block.words(b, K.and.l(B.Block.is_bare(b), B.Blocks.are_bare(r), g))), each.low(r, K.and.r(B.Block.is_bare(b), B.Blocks.are_bare(r), g)))

def if.low(open: Bool, +bs: List<&2, Fl.Block>, g: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Funs.if(open, bs)), 32768) == True{} : Bool}:
  match open:
    case True{}:
      walk.low(bs, Sl.Blocks.home(bs), bs, g)
    case False{}:
      each.low(bs, g)

def funs.low(+bs: List<&2, Fl.Block>, h: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Home.funs(bs)), 32768) == True{} : Bool}:
  +js = Sl.Home.blocks(bs)
  if.low(Sl.Blocks.are_open(js), js, Jn.home.bare(bs, h))

# FACT: an object of bare blocks
def obj.low(+bs: List<&2, Fl.Block>, h: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Bodies.low(Oj.Obj.bs(Ob.Obj.of(Sl.Home.funs(bs))), 32768) == True{} : Bool}:
  %Equal.sym(Ob.Obj, Ob.Obj.funs(Sl.Home.funs(bs), Ob.Obj.empty()), Oj.adds(Oj.Funs.put(Sl.Home.funs(bs)), Ob.Obj.empty()), Oj.funs(Sl.Home.funs(bs), Ob.Obj.empty())) : {So.Bodies.low(Oj.Obj.bs(_), 32768) == True{} : Bool}
  So.adds.low(Oj.Funs.put(Sl.Home.funs(bs)), Ob.Obj.empty(), 32768, funs.low(bs, h), {==})

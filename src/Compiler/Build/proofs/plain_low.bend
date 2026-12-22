# Build: each function takes few words
# ====================================
#
# A block of a program takes at most 23 values, or one value and what it captured. So the
# number of its function type is small, and so is the largest one of a program.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_cells.bend as C
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_parts.bend as P
import ../../Link/proofs/num_module.bend as M
import ./walk_bare.bend as B
import ./status_objs.bend as So
import ./status_sums.bend as Su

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

def funs.low(bs: List<&2, Fl.Block>, +h: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Blocks.funs(bs)), 32768) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      body.low(Em.Fun.put(Sl.Block.fun(b)), Oj.Funs.put(Sl.Blocks.funs(rest)), (%Equal.sym(U32, Type.of(Em.Fun.put(Sl.Block.fun(b))), Em.Type.words(Words(Sl.Block.fun(b))), put.type(Sl.Block.fun(b))) : Low(_); block.words(b, K.and.l(B.Block.is_bare(b), B.Blocks.are_bare(rest), h))),
        funs.low(rest, K.and.r(B.Block.is_bare(b), B.Blocks.are_bare(rest), h)))

# FACT: an object of bare blocks
def obj.low(+bs: List<&2, Fl.Block>, h: {B.Blocks.are_bare(bs) == True{} : Bool}) -> {So.Bodies.low(Oj.Obj.bs(Ob.Obj.of(Sl.Blocks.funs(bs))), 32768) == True{} : Bool}:
  %Equal.sym(Ob.Obj, Ob.Obj.funs(Sl.Blocks.funs(bs), Ob.Obj.empty()), Oj.adds(Oj.Funs.put(Sl.Blocks.funs(bs)), Ob.Obj.empty()), Oj.funs(Sl.Blocks.funs(bs), Ob.Obj.empty())) : {So.Bodies.low(Oj.Obj.bs(_), 32768) == True{} : Bool}
  So.adds.low(Oj.Funs.put(Sl.Blocks.funs(bs)), Ob.Obj.empty(), 32768, funs.low(bs, h), {==})

# Programs
# --------

# the type of the function f
def Fine(f: Lk.Func) -> Data:
  Low(Lk.Func.type(f))

def slots.low(ss: L.Ss(), h: C.Slots.All(ss, f => Fine(f))) -> Low(Lk.Slots.top(ss)):
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, r) = h
      slots.low(rest, r)
    case Con{Lk.Slot.fn{+f}, +rest}:
      (a, r) = h
      Su.max.low(Lk.Func.type(f), Lk.Slots.top(rest), 32768, a, slots.low(rest, r))

def top.plus(a: Lk.Sum, b: Lk.Sum) -> {M.Top(P.Plus(a, b)) == U32.max(M.Top(a), M.Top(b)) : U32}:
  match a:
    case Lk.Sum{size, types, entries, names, top, next, over}:
      match b:
        case Lk.Sum{size1, types1, entries1, names1, top1, next1, over1}:
          {==}

# FACT: the largest type of a program whose functions are all fine
def sum.low(ps: P.Ps(), h: P.Each(ps, ss => C.Slots.All(ss, f => Fine(f)))) -> Low(M.Top(P.Sum(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      (a, r) = h
      %Equal.sym(U32, M.Top(P.Plus(Lk.Slots.sum(ss, i), P.Sum(rest))), U32.max(Lk.Slots.top(ss), M.Top(P.Sum(rest))), top.plus(Lk.Slots.sum(ss, i), P.Sum(rest))) : Low(_)
      Su.max.low(Lk.Slots.top(ss), M.Top(P.Sum(rest)), 32768, slots.low(ss, a), sum.low(rest, r))

# Build: each function takes few words
# ====================================
#
# A block of a program takes at most 23 values, or one value and what it captured. So the
# number of its function type is small.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_nat.bend as T
import ../../Link/proofs/num_tree.bend as R
import ../../Link/proofs/num_first.bend as Fi
import ../../Link/proofs/num_whole.bend as W
import ../../Flat/proofs/wasm_size.bend as Wz
import ./walk_bare.bend as B
import ./status_objs.bend as So
import ./plain_form.bend as Pf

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

# Push/set counter < 2^31 when 2 * ps < 2^32
# ------------------------------------------

def mul2.ge.double(+n: Nat) -> {Nat.is_le(Nat.double(n), Nat.mul(2n, n)) == True{} : Bool}:
  Li.lin([Nat.double(n), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}], Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}, {==}, (Pf.two.down(n), {==}))

def lt.pow2(+e: Nat, +u: U32, +q: U32, +he: {Nat.is_le(1n+e, 32n) == True{} : Bool}, +eu: {U32.shln(1, e) == u : U32}, h: {N.fits(e, U32.to_nat(q)) == True{} : Bool}) -> {U32.is_lt(q, u) == True{} : Bool}:
  +n = U32.to_nat(q)
  +lt_two = W.fits.two(e, n, h)
  +e_half = Equal.trans(Nat, U32.to_nat(u), Lk.Pages.half(e), R.Two(e), Equal.sym(Nat, Lk.Pages.half(e), U32.to_nat(u), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.shln(1, e), u, eu)), R.half.two(e, he))
  %Equal.sym(Bool, U32.is_lt(q, u), Nat.is_lt(n, U32.to_nat(u)), T.lt.to(q, u)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(u), R.Two(e), e_half) : {Nat.is_lt(n, _) == True{} : Bool}
  lt_two

def ps.lt.u31(+q: U32, h: {N.fits(32n, Nat.mul(2n, U32.to_nat(q))) == True{} : Bool}) -> {U32.is_lt(q, 2147483648) == True{} : Bool}:
  +n = U32.to_nat(q)
  lt.pow2(31n, 2147483648, q, {==}, {==}, Fi.fits.less(1n, 31n, n, N.fits.le(32n, Q.times2(1n, n), Nat.mul(2n, n), mul2.ge.double(n), h)))

def t_out.eq(+t: U32, +xs: List<&2, Em.Instr>, h: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648) == True{} : Bool}) -> {So.Body.t_out(t, xs) == t : U32}:
  %Equal.sym(Bool, U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648), True{}, h) : {Ob.If.u32(_, u => t, u => 4294967295) == t : U32}
  {==}

def body.low(b: Em.Body, +rest: List<&2, Em.Body>, h: Low(Type.of(b)), hp: {N.fits(32n, 7n+Wz.Fun.size(b)) == True{} : Bool}, g: {So.Funs.low(rest, 32768) == True{} : Bool}) -> {So.Funs.low(Con{b, rest}, 32768) == True{} : Bool}:
  match b:
    case Em.Body{+t, +ls, +xs}:
      +b0 = {Em.Body{t, ls, xs} : Em.Body}
      +q = Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0}))
      +hlt = ps.lt.u31(q, N.fits.le(32n, Nat.mul(2n, U32.to_nat(q)), 7n+Wz.Fun.size(b0), Wz.ps.le.body(b0), hp))
      +et = t_out.eq(t, xs, hlt)
      K.and.i(U32.is_lt(So.Body.t_out(t, xs), 32768), So.Funs.low(rest, 32768), (%Equal.sym(U32, So.Body.t_out(t, xs), t, et) : Low(_); h), g)

def each.low(bs: List<&2, Fl.Block>, +g: {B.Blocks.are_bare(bs) == True{} : Bool}, +hs: {N.fits(32n, Wz.Sum(bs)) == True{} : Bool}) -> {So.Funs.low(Oj.Funs.put(Sl.Blocks.each(bs)), 32768) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +f = Sl.Block.fun(b)
      +hf = N.fits.le(32n, Wz.Fun.load(f), Nat.add(Wz.Fun.load(f), Wz.Sum(r)), Li.lin([Wz.Fun.load(f), Wz.Sum(r)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hs)
      +hr = N.fits.le(32n, Wz.Sum(r), Nat.add(Wz.Fun.load(f), Wz.Sum(r)), Li.lin([Wz.Fun.load(f), Wz.Sum(r)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), hs)
      body.low(Em.Fun.put(f), Oj.Funs.put(Sl.Blocks.each(r)),
        (%Equal.sym(U32, Type.of(Em.Fun.put(f)), Em.Type.words(Words(f)), put.type(f)) : Low(_); block.words(b, K.and.l(B.Block.is_bare(b), B.Blocks.are_bare(r), g))),
        hf, each.low(r, K.and.r(B.Block.is_bare(b), B.Blocks.are_bare(r), g), hr))

# FACT: an object of plain bare blocks with WASM load < 2^32
def obj.low(+bs: List<&2, Fl.Block>, +ep: {Sl.Home.funs(bs) == Sl.Blocks.each(bs) : List<&2, Nt.Fun>}, h: {B.Blocks.are_bare(bs) == True{} : Bool}, hs: {N.fits(32n, Wz.Sum(bs)) == True{} : Bool}) -> {So.Bodies.low(Oj.Obj.bs(Ob.Obj.of(Sl.Home.funs(bs))), 32768) == True{} : Bool}:
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), ep) : {So.Bodies.low(Oj.Obj.bs(Ob.Obj.of(_)), 32768) == True{} : Bool}
  %Equal.sym(Ob.Obj, Ob.Obj.funs(Sl.Blocks.each(bs), Ob.Obj.empty()), Oj.adds(Oj.Funs.put(Sl.Blocks.each(bs)), Ob.Obj.empty()), Oj.funs(Sl.Blocks.each(bs), Ob.Obj.empty())) : {So.Bodies.low(Oj.Obj.bs(_), 32768) == True{} : Bool}
  So.adds.low(Oj.Funs.put(Sl.Blocks.each(bs)), Ob.Obj.empty(), 32768, each.low(bs, h, hs), {==})

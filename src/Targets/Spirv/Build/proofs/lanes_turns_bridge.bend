# From Native in the state to Native in the link
# ==============================================
#
# For Turns.law of ./lanes_turns.bend: it speaks of the run with the functions of Select, and Ways.hops.law of ./lanes_hops.bend of the run with all functions of the linked program.
#
# LEMMA more: these are more functions. LEMMA runs: those of the runtime are there. LEMMA alone: a way that comes to no call comes to none there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_linked.bend as Sk
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../Link/spec.bend as Lks
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ins_walk.bend as Wk
import ./alone_more.bend as Mr
import ./alone_wider.bend as Aw
import ./lane_twice.bend as Tw
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lane_named.bend as Nm
import ./lane_out_names.bend as On
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ./lanes_program.bend as Pr
import ./lanes_link.bend as Lk
import ./lanes_turns.bend as Tu
import ./lanes_ways.bend as Wy
import ./lanes_wider_runs.bend as Wr

def Fns() -> Data:
  List<&2, Nt.Fun>

def Words() -> Data:
  Bl.Words()

# The functions
# -------------

# all functions of the linked program
def New(x: Ss.Fix) -> Fns():
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Aw.All(y, st, ps)

def Once(x: Ss.Fix) -> Data:
  Nu.DistinctKeys(Lks.Source.bodies(Lk.Fix.source(x)))

# LEMMA
def more(x: Ss.Fix, d: Once(x)) -> Mr.More(Bl.Lane.fs(x), New(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      +as = List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st))
      +qs = Nt.Parts.funs(Pr.Parts.both(ps))
      +old = Nt.Parts.funs(Raw.Parts.sel(ps))
      Aw.more(Aw.app(as, old), Aw.All(y, st, ps), Aw.once(y, st, ps, d), Aw.each.app(as, old, Aw.app(as, qs), Aw.each.left(as, qs), Aw.each.right(as, qs, old, Aw.parts(ps))))

def found.up(a: Maybe<&2, Nt.Fun>, +b: Maybe<&2, Nt.Fun>, +d: Nt.Fun, h: Mr.Finds(a, b), +e: {a == Some{d} : Maybe<&2, Nt.Fun>}) -> {b == Some{d} : Maybe<&2, Nt.Fun>}:
  match h:
    case Inl{+z}:
      K.none.some(Nt.Fun, {b == Some{d} : Maybe<&2, Nt.Fun>}, d, (%z : {_ == Some{d} : Maybe<&2, Nt.Fun>}; e))
    case Inr{+z}:
      %z : {_ == Some{d} : Maybe<&2, Nt.Fun>}
      e

def funs.up(ds: Fns(), +fs: Fns(), +gs: Fns(), +m: Mr.More(fs, gs), h: Gc.Funs.in(ds, fs)) -> Gc.Funs.in(ds, gs):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{+a, b}:
      (found.up(Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), Nt.Fun{f, n, c}, Mr.finds(fs, gs, m, f), a), funs.up(rest, fs, gs, m, b))

# LEMMA
def runs(x: Ss.Fix, d: Once(x)) -> Iq.Runs(New(x)):
  match x:
    case Ss.Fix{+y, +q, +max, +st, +ps}:
      Wy.runs.of(y, New(Ss.Fix{y, q, max, st, ps}), funs.up(Rl.Runtime.funs(y), Bl.Lane.fs(Ss.Fix{y, q, max, st, ps}), New(Ss.Fix{y, q, max, st, ps}), more(Ss.Fix{y, q, max, st, ps}, d), Sk.whole(Rl.Runtime.funs(y), st, ps, {==})))

# the code of a function
def code(+x: Ss.Fix, +m: Mr.More(Bl.Lane.fs(x), New(x)), +f: Nt.Fn, +ws: Words(), +c: Nt.Ins, h: Tu.Code.is(x, f, ws, c)) -> {Wk.Code(f, ws, New(x)) == Some{c} : Maybe<&2, Nt.Ins>}:
  Wr.code.up(Nt.Fun.find(Bl.Lane.fs(x), f), Nt.Fun.find(New(x), f), List.length(&2, Nt.Wd, ws), c, Mr.finds(Bl.Lane.fs(x), New(x), m, f), h)

# A function takes a word at least, but for two
# ---------------------------------------------

# the two of the runtime with no word
def Bare() -> List<&2, Nt.Fn>:
  [Nt.Fn.rt{Rt.Rt.array.chunk()}, Nt.Fn.rt{Rt.Rt.tidy.sweep()}]

def Some.word(n: Nat, +f: Nt.Fn) -> Bool:
  match n:
    case 0n:
      Tu.Fns.has(Bare(), f)
    case 1n+_:
      True{}

def Pos.one(d: Nt.Fun) -> Data:
  match d:
    case Nt.Fun{+f, +n, _}:
      {Some.word(n, f) == True{} : Bool}

def Pos(fs: Fns()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{d, rest}:
      Gc.And(Pos.one(d), Pos(rest))

def both(d: Nt.Fun, +rest: Fns(), h: Pos.one(d), k: Pos(rest)) -> Pos(Con{d, rest}):
  (h, k)

def pos.app(as: Fns(), +bs: Fns(), h: Pos(as), +k: Pos(bs)) -> Pos(List.append(&2, Nt.Fun, as, bs)):
  match as h:
    case Nil{} _:
      k
    case Con{+d, +rest} Tuple{a, b}:
      (a, pos.app(rest, bs, b, k))

def pos.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) -> Pos.one(Sl.Fun.of(m, f, 1n+n, c)):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pos.gen(g: Sl.Gen, +f: Nt.Fn, +n: Nat) -> Pos.one(Sl.Gen.fun(g, f, 1n+n)):
  match g:
    case Sl.Gen{+c, +m}:
      pos.of(m, f, n, c)

def pos.block(b: Fl.Block) -> Pos.one(Sl.Block.fun(b)):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      pos.gen(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, n)
    case Fl.Block{+f, Fl.Way.fun{True{}}, +n, +c}:
      pos.gen(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, 4n), f, 3n)
    case Fl.Block{+f, Fl.Way.fun{False{}}, +n, +c}:
      pos.gen(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, 3n), f, 2n)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      pos.gen(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 1n)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      pos.gen(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 1n)

def pos.fast(b: Fl.Block) -> Pos.one(Sl.Fun.fast(b)):
  match b:
    case Fl.Block{+f, _, +n, +c}:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      pos.gen(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, n)

def pos.walk(t: Sl.Walk, +b: Fl.Block) -> Pos.one(Sl.Fun.walk(t, b)):
  match t:
    case Sl.Walk.new{_, _}:
      pos.fast(b)
    case Sl.Walk.size{_, _}:
      pos.block(b)
    case Sl.Walk.get{_, _}:
      pos.block(b)
    case Sl.Walk.set{_, _}:
      pos.block(b)
    case Sl.Walk.none{}:
      pos.block(b)

def pos.each(bs: List<&2, Fl.Block>) -> Pos(Sl.Blocks.each(bs)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      both(Sl.Block.fun(b), Sl.Blocks.each(rest), pos.block(b), pos.each(rest))

def pos.walks(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Pos(Sl.Funs.walk(bs, h, all)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      both(Sl.Fun.walk(Sl.Walk.of(h, all, b), b), Sl.Funs.walk(rest, h, all), pos.walk(Sl.Walk.of(h, all, b), b), pos.walks(rest, h, all))

def pos.if(b: Bool, +bs: List<&2, Fl.Block>) -> Pos(Sl.Funs.if(b, bs)):
  match b:
    case True{}:
      pos.walks(bs, Sl.Blocks.home(bs), bs)
    case False{}:
      pos.each(bs)

def pos.parts(ps: List<&2, Fs.Part>) -> Pos(Nt.Parts.funs(Raw.Parts.sel(ps))):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{_, +bs}, +rest}:
      pos.app(Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest)), pos.if(Sl.Blocks.are_open(bs), bs), pos.parts(rest))

def Is.pos(fs: Fns()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+f, +n, _}, rest}:
      Some.word(n, f) && Is.pos(rest)

def pos.is(fs: Fns(), +h: {Is.pos(fs) == True{} : Bool}) -> Pos(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      (K.and.l(Some.word(n, f), Is.pos(rest), h), pos.is(rest, K.and.r(Some.word(n, f), Is.pos(rest), h)))

def pos.runtime(+y: Rt.Layout) -> Pos(Rl.Runtime.funs(y)):
  pos.is(Rl.Runtime.funs(y), {==})

def pos(x: Ss.Fix) -> Pos(Bl.Lane.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      pos.app(List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Raw.Parts.sel(ps)), pos.app(Rl.Runtime.funs(y), Sl.Blocks.sel(st), pos.runtime(y), pos.if(Sl.Blocks.are_open(st), st)), pos.parts(ps))

def zero.one(n: Nat, +g: Nt.Fn, +f: Nt.Fn, +c0: Nt.Ins, +c: Nt.Ins, +q: {g == f : Nt.Fn}, h: {Some.word(n, g) == True{} : Bool}, e: {Nt.Fun.code(Some{Nt.Fun{g, n, c0}}, 0n) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Tu.Fns.has(Bare(), f) == True{} : Bool}:
  match n:
    case 0n:
      %q : {Tu.Fns.has(Bare(), _) == True{} : Bool}
      h
    case 1n+_:
      K.none.some(Nt.Ins, {Tu.Fns.has(Bare(), f) == True{} : Bool}, c, e)

def zero.if(b: Bool, +g: Nt.Fn, +n: Nat, +c0: Nt.Ins, +rest: Fns(), +f: Nt.Fn, +c: Nt.Ins, +q: {Nt.Fn.is_eq(g, f) == b : Bool}, h: {Some.word(n, g) == True{} : Bool}, e: {Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{g, n, c0}, _ => Nt.Fun.find(rest, f)), 0n) == Some{c} : Maybe<&2, Nt.Ins>},
  ih: {Nt.Fun.code(Nt.Fun.find(rest, f), 0n) == Some{c} : Maybe<&2, Nt.Ins>} -> {Tu.Fns.has(Bare(), f) == True{} : Bool}) -> {Tu.Fns.has(Bare(), f) == True{} : Bool}:
  match b:
    case True{}:
      zero.one(n, g, f, c0, c, Sm.fn.eq(g, f, q), h, e)
    case False{}:
      ih(e)

# a function with no word is one of the two
def zero(fs: Fns(), +f: Nt.Fn, +c: Nt.Ins, h: Pos(fs), e: {Nt.Fun.code(Nt.Fun.find(fs, f), 0n) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Tu.Fns.has(Bare(), f) == True{} : Bool}:
  match fs h:
    case Nil{} _:
      K.none.some(Nt.Ins, {Tu.Fns.has(Bare(), f) == True{} : Bool}, c, e)
    case Con{Nt.Fun{+g, +n, +c0}, +rest} Tuple{a, +b}:
      zero.if(Nt.Fn.is_eq(g, f), g, n, c0, rest, f, c, {==}, a, e, z => zero(rest, f, c, b, z))

def Out(+x: Ss.Fix, +f: Nt.Fn) -> Data:
  {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), f) == False{} : Bool}

def out.two(b: Bool, +x: Ss.Fix, +f: Nt.Fn, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +q: {Nt.Fn.is_eq(Nt.Fn.rt{Rt.Rt.tidy.sweep()}, f) == b : Bool}, e: {(b || False{}) == True{} : Bool}) -> Out(x, f):
  match b:
    case True{}:
      %Sm.fn.eq(Nt.Fn.rt{Rt.Rt.tidy.sweep()}, f, q) : Out(x, _)
      On.out(x, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, fine, lanes, ({==}, ({==}, {==})))
    case False{}:
      K.ff(Out(x, f), e)

def out.one(b: Bool, +x: Ss.Fix, +f: Nt.Fn, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +q: {Nt.Fn.is_eq(Nt.Fn.rt{Rt.Rt.array.chunk()}, f) == b : Bool}, e: {(b || Tu.Fns.has([Nt.Fn.rt{Rt.Rt.tidy.sweep()}], f)) == True{} : Bool}) -> Out(x, f):
  match b:
    case True{}:
      %Sm.fn.eq(Nt.Fn.rt{Rt.Rt.array.chunk()}, f, q) : Out(x, _)
      On.out(x, Nt.Fn.rt{Rt.Rt.array.chunk()}, fine, lanes, ({==}, ({==}, {==})))
    case False{}:
      out.two(Nt.Fn.is_eq(Nt.Fn.rt{Rt.Rt.tidy.sweep()}, f), x, f, fine, lanes, {==}, e)

# LEMMA: so no call goes to a function with no word
def none(+x: Ss.Fix, +f: Nt.Fn, +c: Nt.Ins, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), e: Tu.Code.is(x, f, Nil{}, c)) -> Out(x, f):
  out.one(Nt.Fn.is_eq(Nt.Fn.rt{Rt.Rt.array.chunk()}, f), x, f, fine, lanes, {==}, zero(Bl.Lane.fs(x), f, c, pos(x), e))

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

# The collector for no words goes on with no words
# ------------------------------------------------

# when a function comes next, it has no words
def Nil.next(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{Con{_, +ws}, 1n+_}, _}:
      {ws == Nil{} : Words()}
    case _:
      Unit

# its gotos have no words
def Goes.nil(c: Nt.Ins) -> Data:
  match c:
    case Nt.Ins.let{_, d}:
      Goes.nil(d)
    case Nt.Ins.if{_, _, _, a, b}:
      Gc.And(Goes.nil(a), Goes.nil(b))
    case Nt.Ins.store{_, _, _, d}:
      Goes.nil(d)
    case Nt.Ins.call{_, _, d}:
      Goes.nil(d)
    case Nt.Ins.goto{_, Nil{}}:
      Unit
    case Nt.Ins.ret{_}:
      Unit
    case _:
      Empty

def on.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> Nil.next(f(x))) -> Nil.next(Nt.Res.word(w, f)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def on.words(w: Maybe<&2, Words()>, -f: Words() -> Nt.Res, h: @+x: Words() -> Nil.next(f(x))) -> Nil.next(Nt.Res.words(w, f)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def on.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, h: @+x: Nat -> Nil.next(f(x))) -> Nil.next(Nt.Res.adr(w, f)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def on.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, h: @+x: Nt.State -> Nil.next(f(x))) -> Nil.next(Nt.Res.state(w, f)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def on.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Nil.next(f(x))) -> Nil.next(Nt.Res.code(w, f)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def on.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, h: @+w: Nt.Wd -> @+s: Nt.State -> Nil.next(f(w)(s))) -> Nil.next(Nt.Res.then(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w)(s)
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def on.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, h: Nil.next(f(Unit{})), k: Nil.next(g(Unit{}))) -> Nil.next(Nt.Res.if(b, f, g)):
  match b:
    case Some{True{}}:
      h
    case Some{False{}}:
      k
    case None{}:
      Unit{}

def goto.if(ok: Bool, +c: Nt.Ins, +p: Nat, +f: Nt.Fn, +s: Nt.State) -> Nil.next(Nt.Res.goto.if(ok, c, _ => Ho.tail(p, f, Nil{}, s))):
  match ok:
    case True{}:
      {==}
    case False{}:
      Unit{}

def goto.fun(d: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +s: Nt.State) -> Nil.next(Nt.Res.goto(d, 0n, _ => Ho.tail(p, f, Nil{}, s))):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      goto.if(Nat.is_eq(m, 0n), c, p, f, s)
    case None{}:
      Unit{}

def nil.exps(s: Nt.State, +ls: Words()) -> {Nt.State.exps(s, Nil{}, ls) == Some{Nil{}} : Maybe<&2, Words()>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def goto.nil(+p: Nat, +i: Nt.Exp, +ls: Words(), +s: Nt.State, +fs: Fns()) -> Nil.next(Ho.run(1n+p, Nt.Ins.goto{i, Nil{}}, ls, s, fs)):
  %Equal.sym(Maybe<&2, Words()>, Nt.State.exps(s, Nil{}, ls), Some{Nil{}}, nil.exps(s, ls)) : Nil.next(Nt.Res.words(_, +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)))))
  on.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), 0n, _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), Nil{}, s)), +x => goto.fun(Nt.Fun.named(fs, Nt.Wd.fn(x)), p, Ho.Name(Nt.Wd.fn(x)), s))

def nexts(n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Fns(), by: Goes.nil(c)) -> Nil.next(Ho.run(n, c, ls, s, fs)):
  match n c by:
    case 0n Nt.Ins.let{+e, +d} +by:
      on.word(Nt.State.exp(s, e, ls), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => nexts(0n, d, Nt.Wds.snoc(ls, w), s, fs, by))
    case 0n Nt.Ins.if{+o, +x, +y, +a, +b} Tuple{h, k}:
      on.if(Nt.State.test(s, o, x, y, ls), u => Ho.run(0n, a, ls, s, fs), u => Ho.run(0n, b, ls, s, fs), nexts(0n, a, ls, s, fs, h), nexts(0n, b, ls, s, fs, k))
    case 0n Nt.Ins.store{+a, +i, +e, +d} +by:
      on.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(0n, d, ls, s2, fs))), +b =>
        on.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(0n, d, ls, s2, fs)), +w => on.state(Nt.State.store(s, b, w), s2 => Ho.run(0n, d, ls, s2, fs), +s2 => nexts(0n, d, ls, s2, fs, by))))
    case 0n Nt.Ins.call{+f, +es, +d} _:
      Unit{}
    case 0n Nt.Ins.goto{+i, +es} _:
      Unit{}
    case 0n Nt.Ins.ret{+e} _:
      on.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), +w => Unit{})
    case 0n Nt.Ins.cell{+a, +b, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.cell{a, b, d}, ls, s, fs)), by)
    case 0n Nt.Ins.set{+a, +b, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.set{a, b, d}, ls, s, fs)), by)
    case 0n Nt.Ins.put{+a, +b, +e, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.put{a, b, e, d}, ls, s, fs)), by)
    case 0n Nt.Ins.grow{+e, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.grow{e, d}, ls, s, fs)), by)
    case 0n Nt.Ins.flat_get{+e, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.flat_get{e, d}, ls, s, fs)), by)
    case 0n Nt.Ins.flat_set{+a, +e, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.flat_set{a, e, d}, ls, s, fs)), by)
    case 0n Nt.Ins.flat_grow{+e, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.flat_grow{e, d}, ls, s, fs)), by)
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.fix{o, x, y, a, f, es, d}, ls, s, fs)), by)
    case 0n Nt.Ins.jump{+f, +es} by:
      Empty.absurd(Nil.next(Ho.run(0n, Nt.Ins.jump{f, es}, ls, s, fs)), by)
    case 0n Nt.Ins.trap{} _:
      Unit{}
    case 1n+(+p) Nt.Ins.let{+e, +d} +by:
      on.word(Nt.State.exp(s, e, ls), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => nexts(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, by))
    case 1n+(+p) Nt.Ins.if{+o, +x, +y, +a, +b} Tuple{h, k}:
      on.if(Nt.State.test(s, o, x, y, ls), u => Ho.run(1n+p, a, ls, s, fs), u => Ho.run(1n+p, b, ls, s, fs), nexts(1n+p, a, ls, s, fs, h), nexts(1n+p, b, ls, s, fs, k))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d} +by:
      on.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(1n+p, d, ls, s2, fs))), +b =>
        on.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(1n+p, d, ls, s2, fs)), +w => on.state(Nt.State.store(s, b, w), s2 => Ho.run(1n+p, d, ls, s2, fs), +s2 => nexts(1n+p, d, ls, s2, fs, by))))
    case 1n+(+p) Nt.Ins.call{+f, +es, +d} +by:
      on.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws =>
        on.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b =>
          on.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => nexts(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, by))))
    case 1n+(+p) Nt.Ins.goto{+i, Nil{}} _:
      goto.nil(p, i, ls, s, fs)
    case 1n+(+p) Nt.Ins.goto{+i, Con{+e, +es}} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.goto{i, Con{e, es}}, ls, s, fs)), by)
    case 1n+_ Nt.Ins.ret{+e} _:
      on.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), +w => Unit{})
    case 1n+(+p) Nt.Ins.cell{+a, +b, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.cell{a, b, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.set{+a, +b, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.set{a, b, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.put{+a, +b, +e, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.put{a, b, e, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.grow{+e, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.grow{e, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.flat_get{+e, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.flat_get{e, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.flat_set{a, e, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.flat_grow{e, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.fix{o, x, y, a, f, es, d}, ls, s, fs)), by)
    case 1n+(+p) Nt.Ins.jump{+f, +es} by:
      Empty.absurd(Nil.next(Ho.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs)), by)
    case 1n+_ Nt.Ins.trap{} _:
      Unit{}

# The way with no call on it
# --------------------------

def Same(+a: Nt.Res, +b: Nt.Res) -> Data:
  {a == b : Nt.Res}

def asked.code(+x: Ss.Fix, +m: Mr.More(Bl.Lane.fs(x), New(x)), +f: Nt.Fn, +vs: Words(), +us: Words(), h: Gc.Alt({Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, us)) == Some{Rl.Collect.code(List.length(&2, Nt.Wd, vs))} : Maybe<&2, Nt.Ins>}, {Nt.Fun.find(Bl.Lane.fs(x), f) == Some{Rt.Fun.collect(List.length(&2, Nt.Wd, vs))} : Maybe<&2, Nt.Fun>})) ->
  Gc.Alt({Nt.Fun.code(Nt.Fun.find(New(x), f), List.length(&2, Nt.Wd, us)) == Some{Rl.Collect.code(List.length(&2, Nt.Wd, vs))} : Maybe<&2, Nt.Ins>}, {Nt.Fun.find(New(x), f) == Some{Rt.Fun.collect(List.length(&2, Nt.Wd, vs))} : Maybe<&2, Nt.Fun>}):
  match h:
    case Inl{a}:
      Inl{code(x, m, f, us, Rl.Collect.code(List.length(&2, Nt.Wd, vs)), a)}
    case Inr{a}:
      Inr{found.up(Nt.Fun.find(Bl.Lane.fs(x), f), Nt.Fun.find(New(x), f), Rt.Fun.collect(List.length(&2, Nt.Wd, vs)), Mr.finds(Bl.Lane.fs(x), New(x), m, f), a)}

def Body(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, c}:
      c

def nil.at(+c0: Nt.Ins, +c: Nt.Ins, e: {Some{c0} == Some{c} : Maybe<&2, Nt.Ins>}, h: Goes.nil(c0)) -> Goes.nil(c):
  %K.some.inj(Nt.Ins, c0, c, e) : Goes.nil(_)
  h

def asked.of(+x: Ss.Fix, +f: Nt.Fn, +us: Words(), +c: Nt.Ins, +cd: Tu.Code.is(x, f, us, c), +n: {List.length(&2, Nt.Wd, us) == 2n : Nat}, h: Gc.Alt({Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, us)) == Some{Rl.Collect.code(0n)} : Maybe<&2, Nt.Ins>}, {Nt.Fun.find(Bl.Lane.fs(x), f) == Some{Rt.Fun.collect(0n)} : Maybe<&2, Nt.Fun>})) -> Goes.nil(c):
  match h:
    case Inl{+a}:
      nil.at(Rl.Collect.code(0n), c, (%a : {_ == Some{c} : Maybe<&2, Nt.Ins>}; cd), (Unit{}, (Unit{}, Unit{})))
    case Inr{+a}:
      nil.at(Body(Rt.Fun.collect(0n)), c, (%n : {Nt.Fun.code(Some{Rt.Fun.collect(0n)}, _) == Some{c} : Maybe<&2, Nt.Ins>}; (%a : {Nt.Fun.code(_, List.length(&2, Nt.Wd, us)) == Some{c} : Maybe<&2, Nt.Ins>}; cd)), (Unit{}, (Unit{}, Unit{})))

# a code of the collector for no words
def asked.nil(+x: Ss.Fix, +f: Nt.Fn, +w: Nt.Wd, +us: Words(), +g: Nt.Fn, +c: Nt.Ins, +cd: Tu.Code.is(x, f, us, c), h: Tw.Asked(Bl.Lane.fs(x), f, Nil{}, w, us, g)) -> Goes.nil(c):
  (_, (+eu, k)) = h
  asked.of(x, f, us, c, cd, Equal.cong(Words(), Nat, z => List.length(&2, Nt.Wd, z), us, [w, Nt.Wd.hdr{0n, g}], eu), k)

def asked.two(+x: Ss.Fix, +f: Nt.Fn, +ws: Words(), +c: Nt.Ins, +n: Nat, +g: Nt.Fn, +us: Words(), +t: Nt.State, +j: Nat, +s: Nt.State, +e: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == Ho.tail(j, g, us, t) : Nt.Res}, by: Goes.nil(c)) -> {us == Nil{} : Words()}:
  %e : Nil.next(_)
  nexts(n, c, ws, s, Bl.Lane.fs(x), by)

# the first code of a way is there
def begun(m: Nat, +x: Ss.Fix, +n: Nat, +g: Nt.Fn, +us: Words(), +t: Nt.State, +e: Nt.Res, h: Tu.Alone.run(m, N.Fns(Ss.Fix.bs(x)), x, n, g, us, t, e)) -> Hp.Ex(Nt.Ins, c => Tu.Code.is(x, g, us, c)):
  match m h:
    case 0n Tuple{+c, Tuple{cd, _}}:
      (c, cd)
    case 1n+_ Tuple{+c, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{cd, _}}}}}}:
      (c, cd)

def Turned(+x: Ss.Fix, +f: Nt.Fn, +ws: Words(), +g: Nt.Fn) -> Data:
  Gc.Alt(Out(x, g), Hp.Ex(Nt.Wd, v => Hp.Ex(Words(), vs => Hp.Ex(Nt.Wd, w => Tw.Asked(New(x), f, Con{v, vs}, w, ws, g)))))

def asked.up(+x: Ss.Fix, +m: Mr.More(Bl.Lane.fs(x), New(x)), +f: Nt.Fn, +vs: Words(), +w: Nt.Wd, +us: Words(), +g: Nt.Fn, h: Tw.Asked(Bl.Lane.fs(x), f, vs, w, us, g)) -> Tw.Asked(New(x), f, vs, w, us, g):
  (a, (b, c)) = h
  (a, (b, asked.code(x, m, f, vs, us, c)))

def out.nil(+x: Ss.Fix, +g: Nt.Fn, +us: Words(), +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +e: {us == Nil{} : Words()}, h: Hp.Ex(Nt.Ins, c => Tu.Code.is(x, g, us, c))) -> Out(x, g):
  (+c, cd) = h
  none(x, g, c, fine, lanes, (%e : Tu.Code.is(x, g, _, c); cd))

def turned.at(vs: Words(), +x: Ss.Fix, +m: Mr.More(Bl.Lane.fs(x), New(x)), +f: Nt.Fn, +ws: Words(), +g: Nt.Fn, +us: Words(), +t: Nt.State, +n: Nat, +j: Nat, +s: Nt.State, +c: Nt.Ins, +w: Nt.Wd, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Tu.Code.is(x, f, ws, c), +e: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == Ho.tail(j, g, us, t) : Nt.Res}, +b: Hp.Ex(Nt.Ins, c => Tu.Code.is(x, g, us, c)),
  h: Tw.Asked(Bl.Lane.fs(x), f, vs, w, ws, g)) -> Turned(x, f, ws, g):
  match vs:
    case Nil{}:
      Inl{out.nil(x, g, us, fine, lanes, asked.two(x, f, ws, c, n, g, us, t, j, s, e, asked.nil(x, f, w, ws, g, c, cd, h)), b)}
    case Con{+v, +vs0}:
      Inr{(v, (vs0, (w, asked.up(x, m, f, Con{v, vs0}, w, ws, g, h))))}

def turned(+x: Ss.Fix, +m: Mr.More(Bl.Lane.fs(x), New(x)), +f: Nt.Fn, +ws: Words(), +g: Nt.Fn, +us: Words(), +t: Nt.State, +n: Nat, +j: Nat, +s: Nt.State, +c: Nt.Ins, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +cd: Tu.Code.is(x, f, ws, c), +e: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == Ho.tail(j, g, us, t) : Nt.Res}, +b: Hp.Ex(Nt.Ins, c => Tu.Code.is(x, g, us, c)),
  h: Gc.Alt(Out(x, g), Hp.Ex(Words(), vs => Hp.Ex(Nt.Wd, w => Tw.Asked(Bl.Lane.fs(x), f, vs, w, ws, g))))) -> Turned(x, f, ws, g):
  match h:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+vs, Tuple{+w, a}}}:
      turned.at(vs, x, m, f, ws, g, us, t, n, j, s, c, w, fine, lanes, cd, e, b, a)

def wy.or(b: Bool, +rest: List<&2, Nt.Fn>, +f: Nt.Fn, h: {(b || Tu.Fns.has(rest, f)) == False{} : Bool}, ih: {Tu.Fns.has(rest, f) == False{} : Bool} -> {Wy.Fns.has(rest, f) == False{} : Bool}) -> {(b || Wy.Fns.has(rest, f)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      ih(h)

def wy.has(fns: List<&2, Nt.Fn>, +f: Nt.Fn, +h: {Tu.Fns.has(fns, f) == False{} : Bool}) -> {Wy.Fns.has(fns, f) == False{} : Bool}:
  match fns:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      wy.or(Nt.Fn.is_eq(g, f), rest, f, h, z => wy.has(rest, f, z))

def to.wy(+x: Ss.Fix, +f: Nt.Fn, +ws: Words(), +g: Nt.Fn, h: Turned(x, f, ws, g)) -> Gc.Alt({Wy.Fns.has(N.Fns(Ss.Fix.bs(x)), g) == False{} : Bool}, Hp.Ex(Nt.Wd, v => Hp.Ex(Words(), vs => Hp.Ex(Nt.Wd, w => Tw.Asked(New(x), f, Con{v, vs}, w, ws, g))))):
  match h:
    case Inl{o}:
      Inl{wy.has(N.Fns(Ss.Fix.bs(x)), g, o)}
    case Inr{a}:
      Inr{a}

def hop.up(+x: Ss.Fix, +m: Mr.More(Bl.Lane.fs(x), New(x)), +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +r: Nt.Res, +nw: {Wr.Wrong(r) == False{} : Bool}, +e: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == r : Nt.Res}) -> {Ho.run(n, c, ws, s, New(x)) == r : Nt.Res}:
  Wr.same(r, Ho.run(n, c, ws, s, New(x)), Ho.run(n, c, ws, s, Bl.Lane.fs(x)), e, nw, Wr.hop(n, c, ws, s, Bl.Lane.fs(x), New(x), m))

# LEMMA
def alone(m: Nat, +x: Ss.Fix, +mo: Mr.More(Bl.Lane.fs(x), New(x)), +n: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +e: Nt.Res, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +nw: {Wr.Wrong(e) == False{} : Bool}, h: Tu.Alone.run(m, N.Fns(Ss.Fix.bs(x)), x, n, f, ws, s, e)) -> Wy.Alone.run(m, N.Fns(Ss.Fix.bs(x)), New(x), n, f, ws, s, e):
  match m h:
    case 0n Tuple{+c, Tuple{+cd, +r}}:
      (c, (code(x, mo, f, ws, c, cd), hop.up(x, mo, n, c, ws, s, e, nw, r)))
    case 1n+(+m0) Tuple{+c, Tuple{+j, Tuple{+g, Tuple{+us, Tuple{+t, Tuple{+cd, Tuple{+r, Tuple{a, +rest}}}}}}}}:
      (c, (j, (g, (us, (t, (code(x, mo, f, ws, c, cd), (hop.up(x, mo, n, c, ws, s, Ho.tail(j, g, us, t), {==}, r), (to.wy(x, f, ws, g, turned(x, mo, f, ws, g, us, t, n, j, s, c, fine, lanes, cd, r, begun(m0, x, j, g, us, t, e, rest), a)), alone(m0, x, mo, j, g, us, t, e, fine, lanes, nw, rest)))))))))

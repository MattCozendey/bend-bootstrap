# Programs: a run names only what the program has (the law step.within)
# ====================================================================

import Base
import ../../Names/impl.bend as Nm
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./rel.bend as R
import ./run_spec.bend as S
import ./val_kit.bend as K
import ./prog_homes.bend as H
import ./prog_vals.bend as V

# States and steps
# ----------------

def Step.in(s: Fl.Step, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>) -> Data:
  match s:
    case Fl.Step.next{t}:
      R.True(H.State.in(t, bk, ps))
    case Fl.Step.done{v}:
      V.Ok(v, bk, ps)
    case _:
      Unit

def FsIn(-fs: List<&2, Fl.Frame>, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>) -> Data:
  R.True(H.Frames.in(fs, bk, ps))

def next.in(+c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.next{Fl.State{c, e, fs}}, bk, ps):
  K.and.i(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), a, K.and.i(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), b, d))

def with.in(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(V.May.in(m, bk, ps)), k: @+x: Fl.Val -> V.Ok(x, bk, ps) -> Step.in(f(x), bk, ps)) -> Step.in(Fl.Step.with(m, f), bk, ps):
  match m:
    case Some{+x}:
      k(x, h)
    case None{}:
      Unit{}

def with2.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Fl.Step, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(V.May.in(m, bk, ps)), g: R.True(V.May.in(n, bk, ps)), k: @+x: Fl.Val -> @+y: Fl.Val -> V.Ok(x, bk, ps) -> V.Ok(y, bk, ps) -> Step.in(f(x, y), bk, ps)) ->
  Step.in(Fl.Step.with2(m, n, f), bk, ps):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y, h, g)
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

# the same when nothing of the two values stays
def with2.any(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Fl.Step, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, k: @+x: Fl.Val -> @+y: Fl.Val -> Step.in(f(x, y), bk, ps)) ->
  Step.in(Fl.Step.with2(m, n, f), bk, ps):
  match m n:
    case Some{+x} Some{+y}:
      k(x, y)
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

# Blocks
# ------

def Block.in(b: Maybe<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match b:
    case Some{Fl.Block{_, _, _, c}}:
      H.Code.in(c, bk, ps)
    case None{}:
      True{}

def find.if(hit: Bool, +b: Fl.Block, +rest: Maybe<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(Block.in(Some{b}, bk, ps)), g: R.True(Block.in(rest, bk, ps))) -> R.True(Block.in(Fl.Block.find.if(hit, b, u => rest), bk, ps)):
  match hit:
    case True{}:
      h
    case False{}:
      g

def find.in(bs: List<&2, Fl.Block>, +f: Nt.Fn, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: R.True(H.Blocks.in(bs, bk, ps))) -> R.True(Block.in(Fl.Block.find(bs, f), bk, ps)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      find.if(Fl.Block.is_at(Fl.Block{g, w, n, c}, f), Fl.Block{g, w, n, c}, Fl.Block.find(rest, f), bk, ps, K.and.l(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), h), find.in(rest, f, bk, ps, K.and.r(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), h)))

def start.in(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), b: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.start(ok, c, vs, fs), bk, ps):
  match ok:
    case True{}:
      next.in(c, vs, fs, bk, ps, a, b, d)
    case False{}:
      Unit{}

def enter.in(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(Block.in(b, bk, ps)), g: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.enter(b, w, vs, fs), bk, ps):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.in(Bool.and(Fl.Way.is_eq(w2, w), Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs, bk, ps, h, g, d)
    case None{}:
      Unit{}

# Ends of blocks
# --------------

def ret.in(+bs: List<&2, Fl.Block>, +v: Fl.Val, fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(v, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.ret(bs, v, fs), bk, ps):
  match fs:
    case Nil{}:
      h
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter.in(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, bk, ps, find.in(bs, f, bk, ps, hb), K.and.i(H.Val.in(v, bk, ps), H.Val.in(vs, bk, ps), h, K.and.r(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), K.and.l(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(rest, bk, ps), d))),
        K.and.r(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(rest, bk, ps), d))

# one value more on the frames, which the runtime's frame f holds
def held.in(+f: Nt.Fn, +a: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, hf: R.True(H.Fn.in(f, bk, ps)), h: V.Ok(a, bk, ps), d: FsIn(fs, bk, ps)) -> FsIn(Con{Fl.Frame{f, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, bk, ps):
  K.and.i(Bool.and(H.Fn.in(f, bk, ps), Bool.and(H.Val.in(a, bk, ps), True{})), H.Frames.in(fs, bk, ps), K.and.i(H.Fn.in(f, bk, ps), Bool.and(H.Val.in(a, bk, ps), True{}), hf, K.and.i(H.Val.in(a, bk, ps), True{}, h, {==})), d)

def pair_a.in(q: Bk.Quan, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(H.Fn.in(Fl.Rt.pair_a(q), bk, ps)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def pair_b.in(q: Bk.Quan, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(H.Fn.in(Fl.Rt.pair_b(q), bk, ps)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# run the value a on the runtime's frame f that holds b
def wait.in(+f: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, hf: R.True(H.Fn.in(f, bk, ps)), h: V.Ok(a, bk, ps), g: V.Ok(b, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.nil{}}, Con{Fl.Frame{f, Fl.Val.con{b, Fl.Val.nil{}}}, fs}}}, bk, ps):
  next.in(Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.nil{}}, Con{Fl.Frame{f, Fl.Val.con{b, Fl.Val.nil{}}}, fs}, bk, ps, {==}, K.and.i(H.Val.in(a, bk, ps), True{}, h, {==}), held.in(f, b, fs, bk, ps, hf, g, d))

def eval.pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: V.Ok(a, bk, ps), g: V.Ok(b, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval.pair(dead, q, a, b, fs), bk, ps):
  match dead:
    case True{}:
      wait.in(Fl.Rt.pair_b(q), b, a, fs, bk, ps, pair_b.in(q, bk, ps), g, h, d)
    case False{}:
      wait.in(Fl.Rt.pair_a(q), a, b, fs, bk, ps, pair_a.in(q, bk, ps), h, g, d)

def eval.two(t: Maybe<&2, Fl.Two>, +bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), +ht: R.True(V.Two.in(t, bk, ps)), h: V.Ok(v, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval.two(bs, t, v, fs), bk, ps):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), q, a, b, fs, bk, ps, K.and.l(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), ht), K.and.r(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), ht), d)
    case None{}:
      ret.in(bs, v, fs, bk, ps, hb, h, d)

def eval.if(data: Bool, +bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), +h: V.Ok(v, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval.if(data, bs, v, fs), bk, ps):
  match data v:
    case True{} _:
      ret.in(bs, v, fs, bk, ps, hb, h, d)
    case False{} Fl.Val.exp{+f, +vs}:
      enter.in(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, bk, ps, find.in(bs, f, bk, ps, hb), K.and.r(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), h), d)
    case False{} Fl.Val.lab{_}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.rfl{}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.opq{}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.tup{_, _, _}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.ctor{_, _}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.nat{_}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.u32{_}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.word{_, _}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.odd{_}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.fun{_, _}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.nil{}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)
    case False{} Fl.Val.con{_, _}:
      eval.two(Fl.Val.two(v), bs, v, fs, bk, ps, hb, V.two.in(v, bk, ps, h), h, d)

def eval.in(+bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), +h: V.Ok(v, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval(bs, v, fs), bk, ps):
  eval.if(Fl.Val.is_data(v), bs, v, fs, bk, ps, hb, h, d)

# Calls
# -----

def app.if(same: Bool, ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), b: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.app.if(same, ok, c, vs, fs), bk, ps):
  match same:
    case True{}:
      start.in(ok, c, vs, fs, bk, ps, a, b, d)
    case False{}:
      Unit{}

def app.enter(b: Maybe<&2, Fl.Block>, +l: Bool, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(Block.in(b, bk, ps)), g: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.app.enter(b, l, vs, fs), bk, ps):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+l2}, +n, +c}}:
      app.if(Nt.Bool.is_eq(l, l2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, bk, ps, h, g, d)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def app.in(+bs: List<&2, Fl.Block>, +l: Bool, f: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(f, bk, ps), g: V.Ok(x, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.app(bs, l, f, x, fs), bk, ps):
  match f:
    case Fl.Val.fun{+j, +vs}:
      app.enter(Fl.Block.find(bs, j), l, Fl.Val.con{x, vs}, fs, bk, ps, find.in(bs, j, bk, ps, hb), K.and.i(H.Val.in(x, bk, ps), H.Val.in(vs, bk, ps), g, K.and.r(H.Fn.in(j, bk, ps), H.Val.in(vs, bk, ps), h)), d)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def apply.fn(t: Bool, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(H.Fn.in(Fl.Rt.apply(t), bk, ps)):
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def rest.in(+t: Bool, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: V.Ok(xs, bk, ps), d: FsIn(fs, bk, ps)) -> FsIn(Fl.Step.apply.rest(t, xs, fs), bk, ps):
  match xs:
    case Fl.Val.con{+a, +b}:
      held.in(Fl.Rt.apply(t), Fl.Val.con{a, b}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.lab{+x0}:
      held.in(Fl.Rt.apply(t), Fl.Val.lab{x0}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.rfl{}:
      held.in(Fl.Rt.apply(t), Fl.Val.rfl{}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.opq{}:
      held.in(Fl.Rt.apply(t), Fl.Val.opq{}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.tup{+x0, +x1, +x2}:
      held.in(Fl.Rt.apply(t), Fl.Val.tup{x0, x1, x2}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.ctor{+x0, +x1}:
      held.in(Fl.Rt.apply(t), Fl.Val.ctor{x0, x1}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.nat{+x0}:
      held.in(Fl.Rt.apply(t), Fl.Val.nat{x0}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.u32{+x0}:
      held.in(Fl.Rt.apply(t), Fl.Val.u32{x0}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.word{+x0, +x1}:
      held.in(Fl.Rt.apply(t), Fl.Val.word{x0, x1}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.odd{+x0}:
      held.in(Fl.Rt.apply(t), Fl.Val.odd{x0}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.fun{+x0, +x1}:
      held.in(Fl.Rt.apply(t), Fl.Val.fun{x0, x1}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.exp{+x0, +x1}:
      held.in(Fl.Rt.apply(t), Fl.Val.exp{x0, x1}, fs, bk, ps, apply.fn(t, bk, ps), h, d)
    case Fl.Val.nil{}:
      d

def apply.if(dead: Bool, t: Bool, +bs: List<&2, Fl.Block>, +f: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(f, bk, ps), g: V.Ok(x, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.apply.if(dead, t, bs, f, x, fs), bk, ps):
  match dead t:
    case True{} _:
      app.in(bs, True{}, f, x, fs, bk, ps, hb, h, g, d)
    case False{} False{}:
      app.in(bs, False{}, f, x, fs, bk, ps, hb, h, g, d)
    case False{} True{}:
      wait.in(Fl.Rt.app(), x, f, fs, bk, ps, {==}, g, h, d)

def apply.in(+bs: List<&2, Fl.Block>, +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(f, bk, ps), +g: V.Ok(xs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.apply(bs, t, f, xs, fs), bk, ps):
  match xs:
    case Fl.Val.nil{}:
      ret.in(bs, f, fs, bk, ps, hb, h, d)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.con{+x, +rest}}:
      apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Fl.Step.apply.rest(t, rest, fs), bk, ps, hb, h, K.and.l(H.Val.in(x, bk, ps), H.Val.in(rest, bk, ps), g), rest.in(t, rest, fs, bk, ps, K.and.r(H.Val.in(x, bk, ps), H.Val.in(rest, bk, ps), g), d))
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.lab{_}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.rfl{}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.opq{}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.tup{_, _, _}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.ctor{_, _}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.nat{_}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.u32{_}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.word{_, _}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.odd{_}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.fun{_, _}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.exp{_, _}}:
      Unit{}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.nil{}}:
      Unit{}
    case Fl.Val.con{Fl.Val.rfl{}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.opq{}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.nat{_}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.u32{_}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.word{_, _}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.odd{_}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.fun{_, _}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.exp{_, _}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.nil{}, _}:
      Unit{}
    case Fl.Val.con{Fl.Val.con{_, _}, _}:
      Unit{}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

# Tests
# -----

def pick.in(hit: Bool, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.pick(hit, h, m, e, fs), bk, ps):
  match hit:
    case True{}:
      next.in(h, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)
    case False{}:
      next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)

def mat.in(v: Fl.Val, +k: List<&2, Word(8n)>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.mat(v, k, h, m, e, fs), bk, ps):
  match v:
    case Fl.Val.lab{+j}:
      pick.in(Sd.Name.is_eq(j, k), h, m, e, fs, bk, ps, hc, b, d)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def test.in(r: Maybe<&2, Bool>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.test(r, h, m, e, fs), bk, ps):
  match r:
    case Some{+c}:
      pick.in(c, h, m, e, fs, bk, ps, hc, b, d)
    case None{}:
      Unit{}

def found.in(v: Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), +i: R.True(V.May.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.found(v, h, m, e, fs), bk, ps):
  match v:
    case Some{+x}:
      next.in(h, Fl.Val.snoc(e, x), fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), V.snoc.in(e, x, bk, ps, b, i), d)
    case None{}:
      next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)

def array.u32(z: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +x: U32, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.two_u32(Fl.Val.u32{x}, z, f), h, m, e, fs), bk, ps):
  match z:
    case Fl.Val.u32{+y}:
      found.in(f(U32.to_nat(x), U32.to_nat(y)), h, m, e, fs, bk, ps, hc, i(U32.to_nat(x), U32.to_nat(y)), b, d)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def array.in(y: Fl.Val, +z: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.two_u32(y, z, f), h, m, e, fs), bk, ps):
  match y:
    case Fl.Val.u32{+x}:
      array.u32(z, f, x, h, m, e, fs, bk, ps, hc, i, b, d)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# an array at a wrapped index
def keep.in(x: Maybe<&2, Fl.Val>, -y: Maybe<&2, Fl.Val>, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>, h: R.True(V.May.in(y, bk, ps))) -> R.True(V.May.in(Fl.Val.if(x, y), bk, ps)):
  match x:
    case Some{_}:
      h
    case None{}:
      {==}

def wrap.in(n: Maybe<&2, Fl.Val>, +v: Fl.Val, +x: U32, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>, i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps))) -> R.True(V.May.in(Fl.Val.wrap(n, v, x, f), bk, ps)):
  match n:
    case Some{Fl.Val.u32{+u}}:
      +j = U32.to_nat(U32.and(x, U32.sub(u, 1)))
      keep.in(Fl.Val.look(v, U32.to_nat(u), j), f(U32.to_nat(u), j), bk, ps, i(U32.to_nat(u), j))
    case None{}:
      {==}
    case Some{Fl.Val.lab{_}}:
      {==}
    case Some{Fl.Val.rfl{}}:
      {==}
    case Some{Fl.Val.opq{}}:
      {==}
    case Some{Fl.Val.tup{_, _, _}}:
      {==}
    case Some{Fl.Val.ctor{_, _}}:
      {==}
    case Some{Fl.Val.nat{_}}:
      {==}
    case Some{Fl.Val.word{_, _}}:
      {==}
    case Some{Fl.Val.odd{_}}:
      {==}
    case Some{Fl.Val.fun{_, _}}:
      {==}
    case Some{Fl.Val.exp{_, _}}:
      {==}
    case Some{Fl.Val.nil{}}:
      {==}
    case Some{Fl.Val.con{_, _}}:
      {==}

def near.some(z: Fl.Val, +n: Fl.Val, +v: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.near(Some{n}, v, z, f), h, m, e, fs), bk, ps):
  match z:
    case Fl.Val.u32{+x}:
      found.in(Fl.Val.wrap(Some{n}, v, x, f), h, m, e, fs, bk, ps, hc, wrap.in(Some{n}, v, x, f, bk, ps, i), b, d)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def near.in(n: Maybe<&2, Fl.Val>, +z: Fl.Val, +v: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.near(n, v, z, f), h, m, e, fs), bk, ps):
  match n:
    case Some{+s}:
      near.some(z, s, v, f, h, m, e, fs, bk, ps, hc, i, b, d)
    case None{}:
      found.in(None{}, h, m, e, fs, bk, ps, hc, {==}, b, d)

def index.in(near: Bool, +v: Fl.Val, +y: Fl.Val, +z: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.index(near, v, y, z, f), h, m, e, fs), bk, ps):
  match near:
    case False{}:
      array.in(y, z, f, h, m, e, fs, bk, ps, hc, i, b, d)
    case True{}:
      near.in(Fl.Val.size(v), z, v, f, h, m, e, fs, bk, ps, hc, i, b, d)

def more.in(v: Fl.Val, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.more(v, h, m, e, fs), bk, ps):
  match v:
    case Fl.Val.con{_, _}:
      next.in(h, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)
    case Fl.Val.nil{}:
      next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def arm.hit(ok: Bool, +vs: Fl.Val, +h: Fl.Code, +o: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(h, bk, ps)), c: R.True(H.Code.in(o, bk, ps)), +g: V.Ok(vs, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.arm.hit(ok, vs, h, o, e, fs), bk, ps):
  match ok:
    case True{}:
      next.in(h, Fl.Val.append(e, vs), fs, bk, ps, a, V.append.in(e, vs, bk, ps, b, g), d)
    case False{}:
      next.in(o, e, fs, bk, ps, c, b, d)

def arm.if(hit: Bool, +n: Nat, +vs: Fl.Val, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(h, bk, ps)), +c: R.True(Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps))), +g: V.Ok(vs, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.arm.if(hit, n, vs, h, o, m, e, fs), bk, ps):
  match hit:
    case True{}:
      arm.hit(Nat.is_eq(n, Fl.Val.length(vs)), vs, h, o, e, fs, bk, ps, a, K.and.l(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps), c), g, b, d)
    case False{}:
      next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps), c), b, d)

def arm.of(v: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(h, bk, ps)), +c: R.True(Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps))), g: R.True(V.View.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.arm.of(v, k, n, h, o, m, e, fs), bk, ps):
  match v:
    case Some{Fl.View{+j, +vs}}:
      arm.if(Sd.Name.is_eq(j, k), n, vs, h, o, m, e, fs, bk, ps, a, c, g, b, d)
    case None{}:
      Unit{}

def arm.in(+v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hc: R.True(Bool.and(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)))), g: V.Ok(v, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.arm(v, k, n, h, o, m, e, fs), bk, ps):
  match v:
    case Fl.Val.odd{+j}:
      pick.in(Sd.Name.is_eq(j, k), o, m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), b, d)
    case Fl.Val.lab{_}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.rfl{}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.opq{}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.tup{_, _, _}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.ctor{_, _}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.nat{_}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.u32{_}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.word{_, _}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.fun{_, _}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.exp{_, _}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.nil{}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)
    case Fl.Val.con{_, _}:
      arm.of(Fl.Val.view(v), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(v, bk, ps, g), b, d)

# Parts of values
# ---------------

def open.in(v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), +g: V.Ok(v, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.open(v, c, e, fs), bk, ps):
  match v:
    case Fl.Val.con{+x, +y}:
      next.in(c, Fl.Val.snoc(Fl.Val.snoc(e, x), y), fs, bk, ps, a, V.snoc.in(Fl.Val.snoc(e, x), y, bk, ps, V.snoc.in(e, x, bk, ps, b, K.and.l(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), K.and.r(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), d)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def if.in(ok: Bool, +t: Fl.State, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(H.State.in(t, bk, ps))) -> Step.in(Fl.Step.if(ok, t), bk, ps):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def split.in(+l: Bool, v: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), +g: R.True(V.Two.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.split(l, v, c, e, fs), bk, ps):
  match v:
    case Some{Fl.Two{+q, +x, +y}}:
      if.in(Nt.Bool.is_eq(l, Cd.Quan.is_dead(q)), Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(e, x), y), fs}, bk, ps,
        next.in(c, Fl.Val.snoc(Fl.Val.snoc(e, x), y), fs, bk, ps, a, V.snoc.in(Fl.Val.snoc(e, x), y, bk, ps, V.snoc.in(e, x, bk, ps, b, K.and.l(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), K.and.r(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), d))
    case None{}:
      Unit{}

def unpair.in(v: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), +g: R.True(V.Two.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.unpair(v, c, e, fs), bk, ps):
  match v:
    case Some{Fl.Two{+q, +x, +y}}:
      next.in(c, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), x), y), fs, bk, ps, a,
        V.snoc.in(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), x), y, bk, ps,
          V.snoc.in(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), x, bk, ps, V.snoc.in(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, bk, ps, b, {==}), K.and.l(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), K.and.r(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), d)
    case None{}:
      Unit{}

def bind.in(v: Maybe<&2, Fl.Val>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, a: R.True(H.Code.in(c, bk, ps)), g: R.True(V.May.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.bind(v, c, e, fs), bk, ps):
  match v:
    case Some{+x}:
      next.in(c, Fl.Val.snoc(e, x), fs, bk, ps, a, V.snoc.in(e, x, bk, ps, b, g), d)
    case None{}:
      Unit{}

def rfl.in(v: Fl.Val, +t: Fl.State, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(H.State.in(t, bk, ps))) -> Step.in(Fl.Step.rfl(v, t), bk, ps):
  match v:
    case Fl.Val.rfl{}:
      h
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# All instructions
# ----------------

def min.of(m: Maybe<Bk.Term>, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.min.of(m, bs, fs), bk, ps):
  match m:
    case Some{Bk.Term.Lab{+k}}:
      ret.in(bs, Fl.Val.lab{k}, fs, bk, ps, hb, {==}, d)
    case None{}:
      Unit{}
    case Some{Bk.Term.Var{_}}:
      Unit{}
    case Some{Bk.Term.Ref{_}}:
      Unit{}
    case Some{Bk.Term.Ann{_, _}}:
      Unit{}
    case Some{Bk.Term.Let{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Typ{_}}:
      Unit{}
    case Some{Bk.Term.Min{_, _}}:
      Unit{}
    case Some{Bk.Term.All{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Lam{_, _}}:
      Unit{}
    case Some{Bk.Term.App{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Sig{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Tup{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Prj{_}}:
      Unit{}
    case Some{Bk.Term.Enu{_}}:
      Unit{}
    case Some{Bk.Term.Mat{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Efq{}}:
      Unit{}
    case Some{Bk.Term.Eql{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Rfl{}}:
      Unit{}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Unit{}

def min.in(a: Fl.Val, b: Fl.Val, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.min(a, b, bs, fs), bk, ps):
  match a b:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, fs, bk, ps, hb, d)
    case Fl.Val.lab{_} Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.opq{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.nil{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.rfl{} _:
      Unit{}
    case Fl.Val.opq{} _:
      Unit{}
    case Fl.Val.tup{_, _, _} _:
      Unit{}
    case Fl.Val.ctor{_, _} _:
      Unit{}
    case Fl.Val.nat{_} _:
      Unit{}
    case Fl.Val.u32{_} _:
      Unit{}
    case Fl.Val.word{_, _} _:
      Unit{}
    case Fl.Val.odd{_} _:
      Unit{}
    case Fl.Val.fun{_, _} _:
      Unit{}
    case Fl.Val.exp{_, _} _:
      Unit{}
    case Fl.Val.nil{} _:
      Unit{}
    case Fl.Val.con{_, _} _:
      Unit{}

def code.in(c: Fl.Code, +bs: List<&2, Fl.Block>, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), +hc: R.True(H.Code.in(c, bk, ps)), +he: V.Ok(e, bk, ps), +hf: FsIn(fs, bk, ps)) -> Step.in(Fl.State.step.of(bs, Fl.State{c, e, fs}), bk, ps):
  match c:
    case Fl.Code.op{+o, +d}:
      with.in(Fl.Op.run(o, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, bk, ps, V.op.in(o, e, bk, ps, he, K.and.l(H.Op.in(o, bk, ps), H.Code.in(d, bk, ps), hc)),
        x => i => next.in(d, Fl.Val.snoc(e, x), fs, bk, ps, K.and.r(H.Op.in(o, bk, ps), H.Code.in(d, bk, ps), hc), V.snoc.in(e, x, bk, ps, he, i), hf))
    case Fl.Code.push{+f, +as, +d}:
      with.in(Fl.Atom.vals(e, as), vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, bk, ps, V.atoms.in(as, e, bk, ps, he, K.and.l(H.Atoms.in(as, bk, ps), H.Code.in(d, bk, ps), K.and.r(H.Fn.in(f, bk, ps), Bool.and(H.Atoms.in(as, bk, ps), H.Code.in(d, bk, ps)), hc))),
        x => i => next.in(d, e, Con{Fl.Frame{f, x}, fs}, bk, ps, K.and.r(H.Atoms.in(as, bk, ps), H.Code.in(d, bk, ps), K.and.r(H.Fn.in(f, bk, ps), Bool.and(H.Atoms.in(as, bk, ps), H.Code.in(d, bk, ps)), hc)), he,
          K.and.i(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(x, bk, ps)), H.Frames.in(fs, bk, ps), K.and.i(H.Fn.in(f, bk, ps), H.Val.in(x, bk, ps), K.and.l(H.Fn.in(f, bk, ps), Bool.and(H.Atoms.in(as, bk, ps), H.Code.in(d, bk, ps)), hc), i), hf)))
    case Fl.Code.open{+a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.open(v, d, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => open.in(x, d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), i, he, hf))
    case Fl.Code.split{+l, +a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.split(l, Fl.Val.two(v), d, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => split.in(l, Fl.Val.two(x), d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), V.two.in(x, bk, ps, i), he, hf))
    case Fl.Code.unpair{+a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => unpair.in(Fl.Val.two(x), d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), V.two.in(x, bk, ps, i), he, hf))
    case Fl.Code.pair{+l, +a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.split(l, Fl.Val.pair(v), d, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => split.in(l, Fl.Val.pair(x), d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), V.pair.in(x, bk, ps, i), he, hf))
    case Fl.Code.data{+a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => if.in(Fl.Val.is_data(x), Fl.State{d, e, fs}, bk, ps, next.in(d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), he, hf)))
    case Fl.Code.rfl{+a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.rfl(v, Fl.State{d, e, fs}), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => rfl.in(x, Fl.State{d, e, fs}, bk, ps, next.in(d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), he, hf)))
    case Fl.Code.mat{+a, +k, +h, +m}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.mat(v, k, h, m, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc)), x => i => mat.in(x, k, h, m, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc), he, hf))
    case Fl.Code.norm{+a, +d}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc)), x => i => bind.in(Fl.Val.norm(x), d, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), H.Code.in(d, bk, ps), hc), V.norm.in(x, bk, ps, i), he, hf))
    case Fl.Code.more{+a, +h, +m}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.more(v, h, m, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc)), x => i => more.in(x, h, m, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc), he, hf))
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.arm(v, k, n, h, o, m, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps))), hc)), x => i => arm.in(x, k, n, h, o, m, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps))), hc), i, he, hf))
    case Fl.Code.num{+l, +a, +h, +m}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.pick(Fl.Val.is_num(l, v), h, m, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc)), x => i => pick.in(Fl.Val.is_num(l, x), h, m, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc), he, hf))
    case Fl.Code.test{+l, +a, +b, +h, +m}:
      with2.any(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.test(Fl.Rel.run(l, x, y), h, m, e, fs), bk, ps, x => y => test.in(Fl.Rel.run(l, x, y), h, m, e, fs, bk, ps, hc, he, hf))
    case Fl.Code.len{+a, +h, +m}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.found(Fl.Val.size(v), h, m, e, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc)), v => i => found.in(Fl.Val.size(v), h, m, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc), V.size.in(Fl.Val.depth(v), bk, ps), he, hf))
    case Fl.Code.at{+a, +n, +j, +h, +m}:
      with.in(Fl.Atom.val(e, a), +v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, j), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), h, m, e, fs)), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc)),
        +v => i => with2.any(Fl.Atom.val(e, n), Fl.Atom.val(e, j), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), h, m, e, fs), bk, ps,
          y => z => index.in(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0), h, m, e, fs, bk, ps, K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), hc), n0 => i0 => V.look.in(v, n0, i0, bk, ps, i), he, hf)))
    case Fl.Code.put{+a, +n, +j, +x, +h, +m}:
      with2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, x), +v => w => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, j), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w)), h, m, e, fs)), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), Bool.and(H.Atom.in(x, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), hc)), V.atom.in(e, x, bk, ps, he, K.and.l(H.Atom.in(x, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Atom.in(x, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), hc))),
        +v => w => i => i2 => with2.any(Fl.Atom.val(e, n), Fl.Atom.val(e, j), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w)), h, m, e, fs), bk, ps,
          y => z => index.in(Fl.Atom.is_nil(n), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w), h, m, e, fs, bk, ps, K.and.r(H.Atom.in(x, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps)), K.and.r(H.Atom.in(a, bk, ps), Bool.and(H.Atom.in(x, bk, ps), Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), hc)), n0 => i0 => V.write.in(v, n0, i0, w, bk, ps, i, i2), he, hf)))
    case Fl.Code.ret{+a}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, fs), bk, ps, V.atom.in(e, a, bk, ps, he, hc), x => i => ret.in(bs, x, fs, bk, ps, hb, i, hf))
    case Fl.Code.eval{+a}:
      with.in(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, fs), bk, ps, V.atom.in(e, a, bk, ps, he, hc), x => i => eval.in(bs, x, fs, bk, ps, hb, i, hf))
    case Fl.Code.app{+l, +f, +a}:
      with2.in(Fl.Atom.val(e, f), Fl.Atom.val(e, a), g => y => Fl.Step.app(bs, l, g, y, fs), bk, ps, V.atom.in(e, f, bk, ps, he, K.and.l(H.Atom.in(f, bk, ps), H.Atom.in(a, bk, ps), hc)), V.atom.in(e, a, bk, ps, he, K.and.r(H.Atom.in(f, bk, ps), H.Atom.in(a, bk, ps), hc)),
        x => y => i => j => app.in(bs, l, x, y, fs, bk, ps, hb, i, j, hf))
    case Fl.Code.apply{+l, +f, +a}:
      with2.in(Fl.Atom.val(e, f), Fl.Atom.val(e, a), g => y => Fl.Step.apply(bs, l, g, y, fs), bk, ps, V.atom.in(e, f, bk, ps, he, K.and.l(H.Atom.in(f, bk, ps), H.Atom.in(a, bk, ps), hc)), V.atom.in(e, a, bk, ps, he, K.and.r(H.Atom.in(f, bk, ps), H.Atom.in(a, bk, ps), hc)),
        x => y => i => j => apply.in(bs, l, x, y, fs, bk, ps, hb, i, j, hf))
    case Fl.Code.jump{+f, +as}:
      with.in(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs), bk, ps, V.atoms.in(as, e, bk, ps, he, K.and.r(H.Fn.in(f, bk, ps), H.Atoms.in(as, bk, ps), hc)), x => i => enter.in(Fl.Block.find(bs, f), Fl.Way.run{}, x, fs, bk, ps, find.in(bs, f, bk, ps, hb), i, hf))
    case Fl.Code.min{+a, +b}:
      with2.in(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.min(x, y, bs, fs), bk, ps, V.atom.in(e, a, bk, ps, he, K.and.l(H.Atom.in(a, bk, ps), H.Atom.in(b, bk, ps), hc)), V.atom.in(e, b, bk, ps, he, K.and.r(H.Atom.in(a, bk, ps), H.Atom.in(b, bk, ps), hc)),
        x => y => i => j => min.in(x, y, bs, fs, bk, ps, hb, hf))
    case Fl.Code.stuck{}:
      Unit{}

def step.if(fine: Bool, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), hc: R.True(H.Code.in(c, bk, ps)), he: V.Ok(e, bk, ps), hf: FsIn(fs, bk, ps)) -> Step.in(Fl.State.step.if(fine, bs, Fl.State{c, e, fs}), bk, ps):
  match fine:
    case True{}:
      code.in(c, bs, e, fs, bk, ps, hb, hc, he, hf)
    case False{}:
      Unit{}

def step.in(+bs: List<&2, Fl.Block>, s: Fl.State, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +hb: R.True(H.Blocks.in(bs, bk, ps)), +h: R.True(H.State.in(s, bk, ps))) -> Step.in(Fl.State.step(bs, s), bk, ps):
  match s:
    case Fl.State{+c, +e, +fs}:
      step.if(Fl.State.is_fine(Fl.State{c, e, fs}), bs, c, e, fs, bk, ps, hb, K.and.l(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), h),
        K.and.l(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), K.and.r(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), h)), K.and.r(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), K.and.r(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), h)))

# The law
# -------

def append.in(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: R.True(H.Blocks.in(as, bk, ps)), +g: R.True(H.Blocks.in(bs, bk, ps))) -> R.True(H.Blocks.in(List.append(&2, Fl.Block, as, bs), bk, ps)):
  match as:
    case Nil{}:
      g
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      V.and.in(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), H.Blocks.in(List.append(&2, Fl.Block, rest, bs), bk, ps), h, k => append.in(rest, bs, bk, ps, k, g))

# all blocks of a closed program, with those of the runtime
def blocks.in(p: Fs.Prog, +bk: Nm.Trie<Bk.Def>, closed: R.True(Bp.Prog.is_closed(p, bk))) -> R.True(H.Blocks.in(Fs.Prog.blocks(p), bk, S.Prog.parts(p))):
  match p:
    case Fs.Prog{+st, +ps}:
      append.in(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))}), bk, ps, {==},
        append.in(Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))}, bk, ps, {==}, (%H.blocks.in(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), bk, ps) : R.True(_); closed)))

def back(s: Fl.Step, +bk: Nm.Trie<Bk.Def>, +p: Fs.Prog, h: Step.in(s, bk, S.Prog.parts(p))) -> S.Step.within(s, bk, p):
  match s:
    case Fl.Step.next{+t}:
      %Equal.sym(Bool, Bp.Homes.within(S.State.homes(t), bk, S.Prog.parts(p)), H.State.in(t, bk, S.Prog.parts(p)), H.state.in(t, bk, S.Prog.parts(p))) : R.True(_)
      h
    case Fl.Step.done{_}:
      Unit{}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def S.step.within(p, bk, closed, s, h):
  back(Fl.State.step(Fs.Prog.blocks(p), s), bk, p, step.in(Fs.Prog.blocks(p), s, bk, S.Prog.parts(p), blocks.in(p, bk, closed), (%H.state.in(s, bk, S.Prog.parts(p)) : R.True(_); h)))

# the last value of a run names only what the program has too
def done.of(+s: Fl.Step, -v: Fl.Val, -bk: Nm.Trie<Bk.Def>, -ps: List<&2, Fs.Part>, e: {s == Fl.Step.done{v} : Fl.Step}, h: Step.in(s, bk, ps)) -> V.Ok(v, bk, ps):
  %e : Step.in(_, bk, ps)
  h

def done.within(+p: Fs.Prog, +bk: Nm.Trie<Bk.Def>, closed: R.True(Bp.Prog.is_closed(p, bk)), +s: Fl.State, h: S.Within(s, bk, p), +v: Fl.Val, e: {Fl.State.step(Fs.Prog.blocks(p), s) == Fl.Step.done{v} : Fl.Step}) -> R.True(Bp.Homes.within(Bp.Val.homes(v, Nil{}), bk, S.Prog.parts(p))):
  %Equal.sym(Bool, Bp.Homes.within(Bp.Val.homes(v, Nil{}), bk, S.Prog.parts(p)), H.Val.in(v, bk, S.Prog.parts(p)) && True{}, H.val.in(v, Nil{}, bk, S.Prog.parts(p))) : R.True(_)
  K.and.i(H.Val.in(v, bk, S.Prog.parts(p)), True{}, done.of(Fl.State.step(Fs.Prog.blocks(p), s), v, bk, S.Prog.parts(p), e, step.in(Fs.Prog.blocks(p), s, bk, S.Prog.parts(p), blocks.in(p, bk, closed), (%H.state.in(s, bk, S.Prog.parts(p)) : R.True(_); h))), {==})

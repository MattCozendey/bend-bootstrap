# roles: a run gives no new label
# ===============================
#
# FACT run: when the code of a program and the values that a state has only have labels of the list bk, so have the state and the value after any steps.
# ../../../../Compiler/Drive/proofs/prog_within.bend, for the labels of label_in.bend in place of the homes.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/val_kit.bend as K
import ./label_in.bend as H
import ./label_vals.bend as V
import ../../../../Compiler/Flow/proofs/view.bend as Vf
import ../../../../Book/proofs/view_term.bend as Vb

# States and steps
# ----------------

def Step.in(s: Fl.Step, -bk: H.Ks(), -ps: H.Base(bk)) -> Data:
  match s:
    case Fl.Step.next{t}: R.True(H.State.in(t, bk, ps))
    case Fl.Step.done{v}: V.Ok(v, bk, ps)
    case _: Unit

def FsIn(-fs: List<&2, Fl.Frame>, -bk: H.Ks(), -ps: H.Base(bk)) -> Data:
  R.True(H.Frames.in(fs, bk, ps))

def next.in(+c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.next{Fl.State{c, e, fs}}, bk, ps):
  K.and.i(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), a, K.and.i(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), b, d))

def with.in(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(V.May.in(m, bk, ps)), k: @+x: Fl.Val -> V.Ok(x, bk, ps) -> Step.in(f(x), bk, ps)) -> Step.in(Fl.Step.with(m, f), bk, ps):
  match m:
    case Some{+x}: k(x, h)
    case None{}: Unit{}

def with2.in(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Fl.Step, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(V.May.in(m, bk, ps)), g: R.True(V.May.in(n, bk, ps)), k: @+x: Fl.Val -> @+y: Fl.Val -> V.Ok(x, bk, ps) -> V.Ok(y, bk, ps) -> Step.in(f(x, y), bk, ps)) ->
  Step.in(Fl.Step.with2(m, n, f), bk, ps):
  match m n:
    case Some{+x} Some{+y}: k(x, y, h, g)
    case Some{_} None{}: Unit{}
    case None{} _: Unit{}

# the same when nothing of the two values stays
def with2.any(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Fl.Step, +bk: H.Ks(), +ps: H.Base(bk), k: @+x: Fl.Val -> @+y: Fl.Val -> Step.in(f(x, y), bk, ps)) ->
  Step.in(Fl.Step.with2(m, n, f), bk, ps):
  match m n:
    case Some{+x} Some{+y}: k(x, y)
    case Some{_} None{}: Unit{}
    case None{} _: Unit{}

# Blocks
# ------

def Block.in(b: Maybe<&2, Fl.Block>, +bk: H.Ks(), +ps: H.Base(bk)) -> Bool:
  match b:
    case Some{Fl.Block{_, _, _, c}}: H.Code.in(c, bk, ps)
    case None{}: True{}

def find.if(hit: Bool, +b: Fl.Block, +rest: Maybe<&2, Fl.Block>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(Block.in(Some{b}, bk, ps)), g: R.True(Block.in(rest, bk, ps))) -> R.True(Block.in(Fl.Block.find.if(hit, b, u => rest), bk, ps)):
  match hit:
    case True{}: h
    case False{}: g

def find.in(bs: List<&2, Fl.Block>, +f: Nt.Fn, +bk: H.Ks(), +ps: H.Base(bk), +h: R.True(H.Blocks.in(bs, bk, ps))) -> R.True(Block.in(Fl.Block.find(bs, f), bk, ps)):
  match bs:
    case Nil{}: {==}
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      find.if(Fl.Block.is_at(Fl.Block{g, w, n, c}, f), Fl.Block{g, w, n, c}, Fl.Block.find(rest, f), bk, ps, K.and.l(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), h), find.in(rest, f, bk, ps, K.and.r(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), h)))

def start.in(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), b: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.start(ok, c, vs, fs), bk, ps):
  match ok:
    case True{}: next.in(c, vs, fs, bk, ps, a, b, d)
    case False{}: Unit{}

def enter.in(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(Block.in(b, bk, ps)), g: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.enter(b, w, vs, fs), bk, ps):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}: start.in(Bool.and(Fl.Way.is_eq(w2, w), Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs, bk, ps, h, g, d)
    case None{}: Unit{}

# Ends of blocks
# --------------

def ret.in(+bs: List<&2, Fl.Block>, +v: Fl.Val, fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(v, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.ret(bs, v, fs), bk, ps):
  match fs:
    case Nil{}: h
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter.in(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, bk, ps, find.in(bs, f, bk, ps, hb), K.and.i(H.Val.in(v, bk, ps), H.Val.in(vs, bk, ps), h, K.and.r(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), K.and.l(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(rest, bk, ps), d))),
        K.and.r(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(rest, bk, ps), d))

# one value more on the frames, which the runtime's frame f holds
def held.in(+f: Nt.Fn, +a: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), hf: R.True(H.Fn.in(f, bk, ps)), h: V.Ok(a, bk, ps), d: FsIn(fs, bk, ps)) -> FsIn(Con{Fl.Frame{f, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, bk, ps):
  K.and.i(Bool.and(H.Fn.in(f, bk, ps), Bool.and(H.Val.in(a, bk, ps), True{})), H.Frames.in(fs, bk, ps), K.and.i(H.Fn.in(f, bk, ps), Bool.and(H.Val.in(a, bk, ps), True{}), hf, K.and.i(H.Val.in(a, bk, ps), True{}, h, {==})), d)

def pair_a.in(q: Bk.Quan, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(H.Fn.in(Fl.Rt.pair_a(q), bk, ps)):
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def pair_b.in(q: Bk.Quan, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(H.Fn.in(Fl.Rt.pair_b(q), bk, ps)):
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

# run the value a on the runtime's frame f that holds b
def wait.in(+f: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), hf: R.True(H.Fn.in(f, bk, ps)), h: V.Ok(a, bk, ps), g: V.Ok(b, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.nil{}}, Con{Fl.Frame{f, Fl.Val.con{b, Fl.Val.nil{}}}, fs}}}, bk, ps):
  next.in(Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.nil{}}, Con{Fl.Frame{f, Fl.Val.con{b, Fl.Val.nil{}}}, fs}, bk, ps, {==}, K.and.i(H.Val.in(a, bk, ps), True{}, h, {==}), held.in(f, b, fs, bk, ps, hf, g, d))

def eval.pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), h: V.Ok(a, bk, ps), g: V.Ok(b, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval.pair(dead, q, a, b, fs), bk, ps):
  match dead:
    case True{}: wait.in(Fl.Rt.pair_b(q), b, a, fs, bk, ps, pair_b.in(q, bk, ps), g, h, d)
    case False{}: wait.in(Fl.Rt.pair_a(q), a, b, fs, bk, ps, pair_a.in(q, bk, ps), h, g, d)

def eval.two(t: Maybe<&2, Fl.Two>, +bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), +ht: R.True(V.Two.in(t, bk, ps)), h: V.Ok(v, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval.two(bs, t, v, fs), bk, ps):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), q, a, b, fs, bk, ps, K.and.l(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), ht), K.and.r(H.Val.in(a, bk, ps), H.Val.in(b, bk, ps), ht), d)
    case None{}: ret.in(bs, v, fs, bk, ps, hb, h, d)

def eval.if(data: Bool, +bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), +h: V.Ok(v, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval.if(data, bs, v, fs), bk, ps):
  match data:
    case True{}: ret.in(bs, v, fs, bk, ps, hb, h, d)
    case False{}:
      Vf.val.at.f(10n, Fl.Step, v, u => Fl.Step.eval.if(False{}, bs, u, fs), u => Fl.Step.eval.two(bs, Fl.Val.two(u), u, fs),
        u => r => @+h0: V.Ok(u, bk, ps) -> FsIn(fs, bk, ps) -> Step.in(r, bk, ps),
        u => h0 => d0 => eval.two(Fl.Val.two(u), bs, u, fs, bk, ps, hb, V.two.in(u, bk, ps, h0), h0, d0), {==},
        f => vs => h0 => d0 => enter.in(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, bk, ps, find.in(bs, f, bk, ps, hb), K.and.r(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), h0), d0))(h, d)

def eval.in(+bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), +h: V.Ok(v, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.eval(bs, v, fs), bk, ps):
  eval.if(Fl.Val.is_data(v), bs, v, fs, bk, ps, hb, h, d)

# Calls
# -----

def app.if(same: Bool, ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), b: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.app.if(same, ok, c, vs, fs), bk, ps):
  match same:
    case True{}: start.in(ok, c, vs, fs, bk, ps, a, b, d)
    case False{}: Unit{}

def app.enter(b: Maybe<&2, Fl.Block>, +l: Bool, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(Block.in(b, bk, ps)), g: V.Ok(vs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.app.enter(b, l, vs, fs), bk, ps):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+l2}, +n, +c}}: app.if(Nt.Bool.is_eq(l, l2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, bk, ps, h, g, d)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}: Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}: Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}: Unit{}
    case None{}: Unit{}

def app.in(+bs: List<&2, Fl.Block>, +l: Bool, f: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(f, bk, ps), g: V.Ok(x, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.app(bs, l, f, x, fs), bk, ps):
  Vf.val.at.f(9n, Fl.Step, f, u => Fl.Step.app(bs, l, u, x, fs), _ => Fl.Step.stuck{},
    u => r => V.Ok(u, bk, ps) -> Step.in(r, bk, ps), _ => _ => Unit{}, {==},
    j => vs => h0 => app.enter(Fl.Block.find(bs, j), l, Fl.Val.con{x, vs}, fs, bk, ps, find.in(bs, j, bk, ps, hb), K.and.i(H.Val.in(x, bk, ps), H.Val.in(vs, bk, ps), g, K.and.r(H.Fn.in(j, bk, ps), H.Val.in(vs, bk, ps), h0)), d))(h)

def apply.fn(t: Bool, +bk: H.Ks(), +ps: H.Base(bk)) -> R.True(H.Fn.in(Fl.Rt.apply(t), bk, ps)):
  match t:
    case True{}: {==}
    case False{}: {==}

def rest.in(+t: Bool, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), h: V.Ok(xs, bk, ps), d: FsIn(fs, bk, ps)) -> FsIn(Fl.Step.apply.rest(t, xs, fs), bk, ps):
  Vf.val.at.f(11n, List<&2, Fl.Frame>, xs, u => Fl.Step.apply.rest(t, u, fs), u => Con{Fl.Frame{Fl.Rt.apply(t), Fl.Val.con{u, Fl.Val.nil{}}}, fs},
    u => r => V.Ok(u, bk, ps) -> FsIn(fs, bk, ps) -> FsIn(r, bk, ps),
    u => h0 => d0 => held.in(Fl.Rt.apply(t), u, fs, bk, ps, apply.fn(t, bk, ps), h0, d0), {==}, _ => d0 => d0)(h, d)

def apply.if(dead: Bool, t: Bool, +bs: List<&2, Fl.Block>, +f: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(f, bk, ps), g: V.Ok(x, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.apply.if(dead, t, bs, f, x, fs), bk, ps):
  match dead t:
    case True{} _: app.in(bs, True{}, f, x, fs, bk, ps, hb, h, g, d)
    case False{} False{}: app.in(bs, False{}, f, x, fs, bk, ps, hb, h, g, d)
    case False{} True{}: wait.in(Fl.Rt.app(), x, f, fs, bk, ps, {==}, g, h, d)

def apply.in(+bs: List<&2, Fl.Block>, +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), h: V.Ok(f, bk, ps), +g: V.Ok(xs, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.apply(bs, t, f, xs, fs), bk, ps):
  Vf.val.at.f2(11n, 12n, Fl.Step, xs, u => Fl.Step.apply(bs, t, f, u, fs), _ => Fl.Step.wrong{},
    u => r => V.Ok(f, bk, ps) -> @+g0: V.Ok(u, bk, ps) -> FsIn(fs, bk, ps) -> Step.in(r, bk, ps), _ => _ => _ => _ => Unit{}, {==},
    h0 => _ => d0 => ret.in(bs, f, fs, bk, ps, hb, h0, d0),
    a => b => h0 => g0 => d0 => Vf.val.at.f(0n, Fl.Step, a, u => Fl.Step.apply(bs, t, f, Fl.Val.con{u, b}, fs), _ => Fl.Step.wrong{},
      u => r => @+g1: V.Ok(Fl.Val.con{u, b}, bk, ps) -> Step.in(r, bk, ps), _ => _ => Unit{}, {==},
      q => g1 => Vf.val.at.f(12n, Fl.Step, b, u => Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, u}, fs), _ => Fl.Step.wrong{},
        u => r => @+g2: V.Ok(Fl.Val.con{Fl.Val.lab{q}, u}, bk, ps) -> Step.in(r, bk, ps), _ => _ => Unit{}, {==},
        x => rest => g2 => apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Fl.Step.apply.rest(t, rest, fs), bk, ps, hb, h0,
          K.and.l(H.Val.in(x, bk, ps), H.Val.in(rest, bk, ps), K.and.r(H.mem(bk, q), Bool.and(H.Val.in(x, bk, ps), H.Val.in(rest, bk, ps)), g2)), rest.in(t, rest, fs, bk, ps, K.and.r(H.Val.in(x, bk, ps), H.Val.in(rest, bk, ps), K.and.r(H.mem(bk, q), Bool.and(H.Val.in(x, bk, ps), H.Val.in(rest, bk, ps)), g2)), d0)))(g1))(g0))(h, g, d)

# Tests
# -----

def pick.in(hit: Bool, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.pick(hit, h, m, e, fs), bk, ps):
  match hit:
    case True{}: next.in(h, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)
    case False{}: next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)

def mat.in(v: Fl.Val, +k: List<&2, Word(8n)>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.mat(v, k, h, m, e, fs), bk, ps):
  Vf.val.at.f(0n, Fl.Step, v, u => Fl.Step.mat(u, k, h, m, e, fs), _ => Fl.Step.stuck{}, _ => r => Step.in(r, bk, ps), _ => Unit{}, {==},
    j => pick.in(Sd.Name.is_eq(j, k), h, m, e, fs, bk, ps, hc, b, d))

def test.in(r: Maybe<&2, Bool>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.test(r, h, m, e, fs), bk, ps):
  match r:
    case Some{+c}: pick.in(c, h, m, e, fs, bk, ps, hc, b, d)
    case None{}: Unit{}

def found.in(v: Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), +i: R.True(V.May.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.found(v, h, m, e, fs), bk, ps):
  match v:
    case Some{+x}: next.in(h, Fl.Val.snoc(e, x), fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), V.snoc.in(e, x, bk, ps, b, i), d)
    case None{}: next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b, d)

def array.u32(z: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +x: U32, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.two_u32(Fl.Val.u32{x}, z, f), h, m, e, fs), bk, ps):
  Vf.val.at.f(6n, Fl.Step, z, u => Fl.Step.array(Fl.Val.two_u32(Fl.Val.u32{x}, u, f), h, m, e, fs), _ => Fl.Step.wrong{}, _ => r => Step.in(r, bk, ps), _ => Unit{}, {==},
    y => found.in(f(U32.to_nat(x), U32.to_nat(y)), h, m, e, fs, bk, ps, hc, i(U32.to_nat(x), U32.to_nat(y)), b, d))

def array.in(y: Fl.Val, +z: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.two_u32(y, z, f), h, m, e, fs), bk, ps):
  Vf.val.at.f(6n, Fl.Step, y, u => Fl.Step.array(Fl.Val.two_u32(u, z, f), h, m, e, fs), _ => Fl.Step.wrong{}, _ => r => Step.in(r, bk, ps), _ => Unit{}, {==},
    x => array.u32(z, f, x, h, m, e, fs, bk, ps, hc, i, b, d))

# an array at a wrapped index
def keep.in(x: Maybe<&2, Fl.Val>, -y: Maybe<&2, Fl.Val>, -bk: H.Ks(), -ps: H.Base(bk), h: R.True(V.May.in(y, bk, ps))) -> R.True(V.May.in(Fl.Val.if(x, y), bk, ps)):
  match x:
    case Some{_}: h
    case None{}: {==}

def wrap.in(n: Maybe<&2, Fl.Val>, +v: Fl.Val, +x: U32, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, -bk: H.Ks(), -ps: H.Base(bk), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps))) -> R.True(V.May.in(Fl.Val.wrap(n, v, x, f), bk, ps)):
  match n:
    case None{}: {==}
    case Some{s}:
      Vf.val.at.f(6n, Maybe<&2, Fl.Val>, s, q => Fl.Val.wrap(Some{q}, v, x, f), _ => None{}, _ => r => R.True(V.May.in(r, bk, ps)), _ => {==}, {==},
        u => (+j = U32.to_nat(U32.and(x, U32.sub(u, 1))); keep.in(Fl.Val.look(v, U32.to_nat(u), j), f(U32.to_nat(u), j), bk, ps, i(U32.to_nat(u), j))))

def near.some(z: Fl.Val, +n: Fl.Val, +v: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.near(Some{n}, v, z, f), h, m, e, fs), bk, ps):
  Vf.val.at.f(6n, Fl.Step, z, u => Fl.Step.array(Fl.Val.near(Some{n}, v, u, f), h, m, e, fs), _ => Fl.Step.wrong{}, _ => r => Step.in(r, bk, ps), _ => Unit{}, {==},
    x => found.in(Fl.Val.wrap(Some{n}, v, x, f), h, m, e, fs, bk, ps, hc, wrap.in(Some{n}, v, x, f, bk, ps, i), b, d))

def near.in(n: Maybe<&2, Fl.Val>, +z: Fl.Val, +v: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.near(n, v, z, f), h, m, e, fs), bk, ps):
  match n:
    case Some{+s}: near.some(z, s, v, f, h, m, e, fs, bk, ps, hc, i, b, d)
    case None{}: found.in(None{}, h, m, e, fs, bk, ps, hc, {==}, b, d)

def index.in(near: Bool, +v: Fl.Val, +y: Fl.Val, +z: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), i: @+a: Nat -> @+b: Nat -> R.True(V.May.in(f(a, b), bk, ps)), +b: V.Ok(e, bk, ps), +d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.array(Fl.Val.index(near, v, y, z, f), h, m, e, fs), bk, ps):
  match near:
    case False{}: array.in(y, z, f, h, m, e, fs, bk, ps, hc, i, b, d)
    case True{}: near.in(Fl.Val.size(v), z, v, f, h, m, e, fs, bk, ps, hc, i, b, d)

def more.in(v: Fl.Val, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps))), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.more(v, h, m, e, fs), bk, ps):
  Vf.val.at.f2(11n, 12n, Fl.Step, v, u => Fl.Step.more(u, h, m, e, fs), _ => Fl.Step.wrong{}, _ => r => V.Ok(e, bk, ps) -> FsIn(fs, bk, ps) -> Step.in(r, bk, ps), _ => _ => _ => Unit{}, {==},
    b0 => d0 => next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b0, d0),
    _ => _ => b0 => d0 => next.in(h, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), H.Code.in(m, bk, ps), hc), b0, d0))(b, d)

def arm.hit(ok: Bool, +vs: Fl.Val, +h: Fl.Code, +o: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(h, bk, ps)), c: R.True(H.Code.in(o, bk, ps)), +g: V.Ok(vs, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.arm.hit(ok, vs, h, o, e, fs), bk, ps):
  match ok:
    case True{}: next.in(h, Fl.Val.append(e, vs), fs, bk, ps, a, V.append.in(e, vs, bk, ps, b, g), d)
    case False{}: next.in(o, e, fs, bk, ps, c, b, d)

def arm.if(hit: Bool, +n: Nat, +vs: Fl.Val, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(h, bk, ps)), +c: R.True(Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps))), +g: V.Ok(vs, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.arm.if(hit, n, vs, h, o, m, e, fs), bk, ps):
  match hit:
    case True{}: arm.hit(Nat.is_eq(n, Fl.Val.length(vs)), vs, h, o, e, fs, bk, ps, a, K.and.l(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps), c), g, b, d)
    case False{}: next.in(m, e, fs, bk, ps, K.and.r(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps), c), b, d)

def arm.of(v: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(h, bk, ps)), +c: R.True(Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps))), g: R.True(V.View.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.arm.of(v, k, n, h, o, m, e, fs), bk, ps):
  match v:
    case Some{Fl.View{+j, +vs}}: arm.if(Sd.Name.is_eq(j, k), n, vs, h, o, m, e, fs, bk, ps, a, c, K.and.r(H.mem(bk, j), H.Val.in(vs, bk, ps), g), b, d)
    case None{}: Unit{}

def arm.in(+v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hc: R.True(Bool.and(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)))), g: V.Ok(v, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.arm(v, k, n, h, o, m, e, fs), bk, ps):
  Vf.val.at.f(8n, Fl.Step, v, u => Fl.Step.arm(u, k, n, h, o, m, e, fs), u => Fl.Step.arm.of(Fl.Val.view(u), k, n, h, o, m, e, fs),
    u => r => V.Ok(u, bk, ps) -> V.Ok(e, bk, ps) -> FsIn(fs, bk, ps) -> Step.in(r, bk, ps),
    u => g0 => b0 => d0 => arm.of(Fl.Val.view(u), k, n, h, o, m, e, fs, bk, ps, K.and.l(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), V.view.in(u, bk, ps, g0), b0, d0), {==},
    j => _ => b0 => d0 => pick.in(Sd.Name.is_eq(j, k), o, m, e, fs, bk, ps, K.and.r(H.Code.in(h, bk, ps), Bool.and(H.Code.in(o, bk, ps), H.Code.in(m, bk, ps)), hc), b0, d0))(g, b, d)

# Parts of values
# ---------------

def open.in(v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), +g: V.Ok(v, bk, ps), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.open(v, c, e, fs), bk, ps):
  Vf.val.at.f(12n, Fl.Step, v, u => Fl.Step.open(u, c, e, fs), _ => Fl.Step.wrong{},
    u => r => @+g0: V.Ok(u, bk, ps) -> Step.in(r, bk, ps), _ => _ => Unit{}, {==},
    x => y => g0 => next.in(c, Fl.Val.snoc(Fl.Val.snoc(e, x), y), fs, bk, ps, a, V.snoc.in(Fl.Val.snoc(e, x), y, bk, ps, V.snoc.in(e, x, bk, ps, b, K.and.l(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g0)), K.and.r(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g0)), d))(g)

def if.in(ok: Bool, +t: Fl.State, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(H.State.in(t, bk, ps))) -> Step.in(Fl.Step.if(ok, t), bk, ps):
  match ok:
    case True{}: h
    case False{}: Unit{}

def split.in(+l: Bool, v: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), +g: R.True(V.Two.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.split(l, v, c, e, fs), bk, ps):
  match v:
    case Some{Fl.Two{+q, +x, +y}}:
      if.in(Nt.Bool.is_eq(l, Cd.Quan.is_dead(q)), Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(e, x), y), fs}, bk, ps,
        next.in(c, Fl.Val.snoc(Fl.Val.snoc(e, x), y), fs, bk, ps, a, V.snoc.in(Fl.Val.snoc(e, x), y, bk, ps, V.snoc.in(e, x, bk, ps, b, K.and.l(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), K.and.r(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), d))
    case None{}: Unit{}

def unpair.in(v: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), +g: R.True(V.Two.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.unpair(v, c, e, fs), bk, ps):
  match v:
    case Some{Fl.Two{+q, +x, +y}}:
      next.in(c, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), x), y), fs, bk, ps, a,
        V.snoc.in(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), x), y, bk, ps,
          V.snoc.in(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), x, bk, ps, V.snoc.in(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, bk, ps, b, H.flag.in(Cd.Quan.is_dead(q), bk, ps)), K.and.l(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), K.and.r(H.Val.in(x, bk, ps), H.Val.in(y, bk, ps), g)), d)
    case None{}: Unit{}

def bind.in(v: Maybe<&2, Fl.Val>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), a: R.True(H.Code.in(c, bk, ps)), g: R.True(V.May.in(v, bk, ps)), b: V.Ok(e, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.bind(v, c, e, fs), bk, ps):
  match v:
    case Some{+x}: next.in(c, Fl.Val.snoc(e, x), fs, bk, ps, a, V.snoc.in(e, x, bk, ps, b, g), d)
    case None{}: Unit{}

def rfl.in(v: Fl.Val, +t: Fl.State, +bk: H.Ks(), +ps: H.Base(bk), h: R.True(H.State.in(t, bk, ps))) -> Step.in(Fl.Step.rfl(v, t), bk, ps):
  Vf.val.at.f(1n, Fl.Step, v, u => Fl.Step.rfl(u, t), _ => Fl.Step.stuck{}, _ => r => Step.in(r, bk, ps), _ => Unit{}, {==}, h)

# All instructions
# ----------------

# a label that names a quantity is its name
def Reads(+k: List<&2, Word(8n)>, m: Maybe<Bk.Quan>) -> Data:
  match m:
    case Some{+q}: {El.Quan.name(q) == k : List<&2, Word(8n)>}
    case None{}: Unit

def reads.if(b: Bool, +k: List<&2, Word(8n)>, +q: Bk.Quan, -m: Maybe<Bk.Quan>, +e: {Sd.Name.is_eq(k, El.Quan.name(q)) == b : Bool}, h: Reads(k, m)) -> Reads(k, El.Quan.read.if(b, q, m)):
  match b:
    case True{}: Equal.sym(List<&2, Word(8n)>, k, El.Quan.name(q), K.name.eq(k, El.Quan.name(q), e))
    case False{}: h

def reads(+k: List<&2, Word(8n)>) -> Reads(k, El.Quan.read(k)):
  reads.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q0{})), k, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{})), {==}, reads.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q1{})), k, Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}), {==},
    reads.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q2{})), k, Bk.Quan.Q2{}, None{}, {==}, Unit{})))

# the least of two quantities is one of them
def least.in(p: Bk.Quan, q: Bk.Quan, +bk: H.Ks(), a: R.True(H.mem(bk, El.Quan.name(p))), b: R.True(H.mem(bk, El.Quan.name(q)))) -> R.True(H.mem(bk, El.Quan.name(El.Quan.min(p, q)))):
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: a
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: a
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: a
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: b
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: a
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: a
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: b
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: b
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: a

def meet.of(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, +k: List<&2, Word(8n)>, +l: List<&2, Word(8n)>, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), a: Reads(k, i), b: Reads(l, j), hk: R.True(H.mem(bk, k)), hl: R.True(H.mem(bk, l)), d: FsIn(fs, bk, ps)) ->
  Step.in(Fl.Step.min.of(El.Eval.meet.of(i, j), bs, fs), bk, ps):
  match i j a b:
    case Some{+p} Some{+q} +a +b:
      ret.in(bs, Fl.Val.lab{El.Quan.name(El.Quan.min(p, q))}, fs, bk, ps, hb,
        least.in(p, q, bk, (%Equal.sym(List<&2, Word(8n)>, El.Quan.name(p), k, a) : R.True(H.mem(bk, _)); hk), (%Equal.sym(List<&2, Word(8n)>, El.Quan.name(q), l, b) : R.True(H.mem(bk, _)); hl)), d)
    case Some{_} None{} _ _: Unit{}
    case None{} Some{_} _ _: Unit{}
    case None{} None{} _ _: Unit{}

def min.in(a: Fl.Val, b: Fl.Val, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), ha: V.Ok(a, bk, ps), hc: V.Ok(b, bk, ps), d: FsIn(fs, bk, ps)) -> Step.in(Fl.Step.min(a, b, bs, fs), bk, ps):
  Vf.val.at.f(0n, Fl.Step, a, u => Fl.Step.min(u, b, bs, fs), _ => Fl.Step.stuck{}, u => r => V.Ok(u, bk, ps) -> Step.in(r, bk, ps), _ => _ => Unit{}, {==},
    i => hi => Vf.val.at.f(0n, Fl.Step, b, u => Fl.Step.min(Fl.Val.lab{i}, u, bs, fs), _ => Fl.Step.stuck{}, u => r => V.Ok(u, bk, ps) -> Step.in(r, bk, ps), _ => _ => Unit{}, {==},
      j => hj => meet.of(El.Quan.read(i), El.Quan.read(j), i, j, bs, fs, bk, ps, hb, reads(i), reads(j), hi, hj, d))(hc))(ha)

def code.in(c: Fl.Code, +bs: List<&2, Fl.Block>, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), +hc: R.True(H.Code.in(c, bk, ps)), +he: V.Ok(e, bk, ps), +hf: FsIn(fs, bk, ps)) -> Step.in(Fl.State.step.of(bs, Fl.State{c, e, fs}), bk, ps):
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
        x => y => i => j => min.in(x, y, bs, fs, bk, ps, hb, i, j, hf))
    case Fl.Code.stuck{}: Unit{}

def step.if(fine: Bool, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), hc: R.True(H.Code.in(c, bk, ps)), he: V.Ok(e, bk, ps), hf: FsIn(fs, bk, ps)) -> Step.in(Fl.State.step.if(fine, bs, Fl.State{c, e, fs}), bk, ps):
  match fine:
    case True{}: code.in(c, bs, e, fs, bk, ps, hb, hc, he, hf)
    case False{}: Unit{}

def step.in(+bs: List<&2, Fl.Block>, s: Fl.State, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), +h: R.True(H.State.in(s, bk, ps))) -> Step.in(Fl.State.step(bs, s), bk, ps):
  match s:
    case Fl.State{+c, +e, +fs}:
      step.if(Fl.State.is_fine(Fl.State{c, e, fs}), bs, c, e, fs, bk, ps, hb, K.and.l(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), h),
        K.and.l(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), K.and.r(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), h)), K.and.r(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps), K.and.r(H.Code.in(c, bk, ps), Bool.and(H.Val.in(e, bk, ps), H.Frames.in(fs, bk, ps)), h)))

# Runs
# ----

# FACT
def run(n: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +bk: H.Ks(), +ps: H.Base(bk), +hb: R.True(H.Blocks.in(bs, bk, ps)), h: Step.in(s, bk, ps)) -> Step.in(Fl.State.run(n, bs, s), bk, ps):
  match n s h:
    case 0n Fl.Step.next{_} h: h
    case 1n+p Fl.Step.next{+t} h: run(p, bs, Fl.State.step(bs, t), bk, ps, hb, step.in(bs, t, bk, ps, hb, h))
    case 0n Fl.Step.done{_} h: h
    case 1n+_ Fl.Step.done{_} h: h
    case 0n Fl.Step.stuck{} _: Unit{}
    case 1n+_ Fl.Step.stuck{} _: Unit{}
    case 0n Fl.Step.wrong{} _: Unit{}
    case 1n+_ Fl.Step.wrong{} _: Unit{}

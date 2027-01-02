# Drive: the end of a block hands on what K does
# ===============================================
#
# Dr.End.code writes the frames first, one instruction for each, then the last instruction.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./code_kit.bend as Ki
import ./tab_kit.bend as Tk
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./drive_ops.bend as Op
import ./drive_does.bend as Do
import ./drive_plain.bend as Pn

def Coded.does(r: Dr.Coded, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Type:
  match r:
    case Dr.Coded{Some{c}, w}:
      Do.Code.does(c, w, cx, x, q, p, env, fs)
    case Dr.Coded{None{}, _}:
      Unit

def coded.if(ok: Bool, -w: Dr.World, -next: Dr.World -> Dr.Coded, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, k: @+e: R.True(ok) -> Coded.does(next(w), cx, x, q, p, env, fs)) ->
  Coded.does(Dr.Coded.if(ok, w, next), cx, x, q, p, env, fs):
  match ok:
    case True{}:
      k({==})
    case False{}:
      Unit{}

# the block u of the world w1 has the template h
def placed.does(r: Dr.Placed, +cx: Dr.Ctx, -next: Nt.Fn -> Dr.World -> Dr.Coded, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, d: F.Placed.fits(r, h, t, lo, w0),
  k: @+u: Nat -> @+w1: Dr.World -> @+f: W.World.fits(w1, t, lo) -> @+g: W.World.grows(w0, w1) -> @+e: {W.Todos.find(W.World.todos(w1), u) == Some{h} : Maybe<&2, Dr.Tpl>} -> Coded.does(next(Dr.Ctx.fn(cx, u), w1), cx, x, q, p, env, fs)) ->
  Coded.does(Dr.Placed.then(r, cx, next), cx, x, q, p, env, fs):
  match r d:
    case Dr.Placed{+u, +w1} Tuple{f, Tuple{g, e}}:
      k(u)(w1)(f)(g)(e)

# a frame that is right has its values, and those below it are right
def push.use(vs: Maybe<&2, Fl.Val>, rest: Maybe<&2, List<&2, Cd.Frame>>, +h: Dr.Tpl, +E: D.Env, -G: Type, -gs: List<&2, Cd.Frame>, e: {R.Push.den(vs, h, E, rest) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
  f: @+v: Fl.Val -> @+hs: List<&2, Cd.Frame> -> @+a: {vs == Some{v} : Maybe<&2, Fl.Val>} -> @+b: {rest == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>} -> @+c: {R.Push.den(Some{v}, h, E, Some{hs}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> G) -> G:
  match vs rest:
    case Some{+v} Some{+hs}:
      f(v)(hs)({==})({==})(e)
    case Some{+v} None{}:
      {\{Dr.Tpl: \{Fl.Way.frame: _ => _ => _ => \{Some: _ => e2 => Ki.none.some(List<&2, Cd.Frame>, G, gs, e2); \{None: e2 => Ki.none.some(List<&2, Cd.Frame>, G, gs, e2); \{}}}; \{Fl.Way.run: _ => _ => _ => _ => e2 => Ki.none.some(List<&2, Cd.Frame>, G, gs, e2); \{Fl.Way.fun: _ => _ => _ => _ => _ => e2 => Ki.none.some(List<&2, Cd.Frame>, G, gs, e2); \{Fl.Way.exp: _ => _ => _ => _ => e2 => Ki.none.some(List<&2, Cd.Frame>, G, gs, e2); \{}}}}}; \{}} : @h2: Dr.Tpl -> @xs2: Maybe<&2, Cd.Val> -> @e2: {D.Frame.den(Some{h2}, D.Env.defs(E), D.Fit.terms{}, v, xs2, None{}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> G}(h, D.Val.den(E, v), e)
    case None{} _:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)

# c comes after the frames ps, which are gs in K
def push.does(ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +c: Fl.Code, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +gs: List<&2, Cd.Frame>, +f: W.World.fits(w, t, lo),
  +e: {R.Pushes.den(ps, R.Cx.env(x), env, kf) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, +b: N.Below(R.Cx.env(x), False{}, fs, kf),
  k: @+own: W.Todos.own(W.World.todos(w), cx, R.Cx.env(x)) -> @calls: W.Entries(R.Cx.env(x)) -> @+fs2: List<&2, Fl.Frame> -> @+b: N.Below(R.Cx.env(x), False{}, fs2, gs) -> N.Runs(p, x, R.Cx.start(x), q, Fl.State{c, env, fs2})) ->
  Coded.does(Dr.Push.codes(ps, cx, c, w), cx, x, q, p, env, fs):
  match ps:
    case Nil{}:
      own => calls => k(own)(calls)(fs)((%Ki.some.inj(List<&2, Cd.Frame>, kf, gs, e) : N.Below(R.Cx.env(x), False{}, fs, _); b))
    case Con{Dr.Push{+h, +as}, +rest}:
      push.use(Fl.Atom.vals(env, as), R.Pushes.den(rest, R.Cx.env(x), env, kf), h, R.Cx.env(x), Coded.does(Dr.Push.codes(ps, cx, c, w), cx, x, q, p, env, fs), gs, e,
        +vs => hs => e1 => e2 => e3 => placed.does(Dr.World.place(w, h), cx, u => w1 => Dr.Push.codes(rest, cx, Fl.Code.push{u, as, c}, w1), h, t, lo, w, x, q, p, env, fs, F.place.go(w, h, t, lo, f),
          +u => w1 => f1 => g1 => e4 => push.does(rest, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, w1, t, lo, x, q, p, env, fs, kf, hs, f1, e2, b,
            own => calls => +fs1 => b1 => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, env, fs1}, Fl.State{c, env, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs1}},
              Op.push.then(Dr.Ctx.fn(cx, u), as, c, env, fs1, Fs.Prog.blocks(p), vs, e1), Kt.ever.zero(x),
              k(G.own.less(w, w1, cx, R.Cx.env(x), g1, own))(calls)(Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs1})(
                {\{Tuple: o1 => \{Tuple: o2 => \{Tuple: o3 => o4 => \{Tuple: b12 => b2 => ((%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(R.Cx.env(x), Dr.Ctx.fn(cx, u)), Some{h}, o1) : {D.Frame.den(_, D.Env.defs(R.Cx.env(x)), D.Fn.gets(R.Cx.env(x), Dr.Ctx.fn(cx, u)), vs, D.Val.den(R.Cx.env(x), vs), D.Stack.den(R.Cx.env(x), fs1)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}; %Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Dr.Ctx.fn(cx, u)), D.Fit.terms{}, o2) : {D.Frame.den(Some{h}, D.Env.defs(R.Cx.env(x)), _, vs, D.Val.den(R.Cx.env(x), vs), D.Stack.den(R.Cx.env(x), fs1)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}; %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Stack.den(R.Cx.env(x), fs1), Some{hs}, b12) : {D.Frame.den(Some{h}, D.Env.defs(R.Cx.env(x)), D.Fit.terms{}, vs, D.Val.den(R.Cx.env(x), vs), _) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}; e3), (%Equal.sym(Bool, N.Fn.waits(R.Cx.env(x), Dr.Ctx.fn(cx, u)), False{}, o3) : R.True(Bool.and(Cd.Bool.is_eq(_, False{}), N.Stack.takes(R.Cx.env(x), fs1, N.Fn.gives(R.Cx.env(x), Dr.Ctx.fn(cx, u))))); %Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), Dr.Ctx.fn(cx, u)), False{}, o4) : R.True(Bool.and(Cd.Bool.is_eq(False{}, False{}), N.Stack.takes(R.Cx.env(x), fs1, _))); b2)); \{}}; \{}}; \{}}; \{}} : @own2: W.Own(R.Cx.env(x), Dr.Ctx.fn(cx, u), h) -> @b3: N.Below(R.Cx.env(x), False{}, fs1, hs) -> N.Below(R.Cx.env(x), False{}, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs1}, gs)}(G.own.find(W.World.todos(w1), u, h, cx, R.Cx.env(x), e4, own), b1))))))

# The last instruction
# --------------------

def atom.use(m: Maybe<&2, Fl.Val>, -E: D.Env, -v: Cd.Val, -G: Type, h: R.Is(D.Vals.den(m, E), v), f: @+u: Fl.Val -> @+e: {m == Some{u} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, u), v) -> G) -> G:
  match m:
    case Some{+u}:
      f(u)({==})(h)
    case None{}:
      Ki.none.some(Cd.Val, G, v, h)

def later.lt(+n: Nat, +m: Nat, +q: Nat, +r: Nat, h: R.True(Nat.is_lt(n, m))) -> R.True(N.Later(n, m, q, r)):
  %Equal.sym(Bool, Nat.is_lt(n, m), True{}, h) : R.True(Bool.or(_, Bool.and(Nat.is_eq(n, m), Nat.is_lt(r, q))))
  {==}

# the block f, of the template h, gets values of terms where K is after m steps
def enters.of(+f: Nt.Fn, +h: Dr.Tpl, +w: Fl.Way, +x: R.Cx, +q: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Cd.Frame>, +m: Nat, +way: {R.Tpl.way(h) == w : Fl.Way}, +o1: {D.Spec.at(R.Cx.env(x), f) == Some{h} : Maybe<&2, Dr.Tpl>},
  +o2: {D.Fn.gets(R.Cx.env(x), f) == D.Fit.terms{} : D.Fit}, +o3: {N.Fn.gives(R.Cx.env(x), f) == False{} : Bool}, l: R.True(Nat.is_lt(R.Cx.start(x), m)), pl: R.Place(h, x, m, vs, gs), b: N.Below(R.Cx.env(x), False{}, fs, gs), c: N.Called(w, f, x, m)) ->
  N.Enters(f, w, x, R.Cx.start(x), q, vs, fs):
  (h, (m, (gs, (way, (later.lt(R.Cx.start(x), m, q, N.Rank.of(f, h), l), (o1,
    ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), f), False{}, o3) : N.Below(R.Cx.env(x), _, fs, gs); b),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), f), D.Fit.terms{}, o2) : N.Place(_, h, x, m, vs, gs); pl),
        (%Equal.sym(Fl.Way, R.Tpl.way(h), w, way) : N.Called(_, f, x, m); c)))))))))

def call.right(+k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, +q: Nat, i: R.End.is(Dr.End.call{k, as}, x, env, gs), calls: W.Entries(R.Cx.env(x)), b: N.Below(R.Cx.env(x), False{}, fs, gs)) ->
  N.End.right(Fl.State{Fl.Code.jump{Nt.Fn.call(k), as}, env, fs}, x, R.Cx.start(x), q):
  match i:
    case Tuple{+vs, Tuple{+d, Tuple{e, Tuple{+fd, Tuple{+m, Tuple{l, Tuple{pl, h}}}}}}}:
      Ki.p3.use({D.Spec.at(R.Cx.env(x), Nt.Fn.call(k)) == Some{R.Call.tpl(d, R.Cx.env(x), k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(R.Cx.env(x), Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(R.Cx.env(x), Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit},
        N.End.right(Fl.State{Fl.Code.jump{Nt.Fn.call(k), as}, env, fs}, x, R.Cx.start(x), q), calls(k)(d)(fd),
        o1 => o3 => o2 => (vs, (e, enters.of(Nt.Fn.call(k), R.Call.tpl(d, R.Cx.env(x), k), Fl.Way.run{}, x, q, vs, fs, gs, m, {==}, o1, o2, o3, l, pl, b, h))))

# The end
# -------

# the block u of the world w1, which grew from w, comes after the first ones
def later.on(w1: Dr.World, +cx: Dr.Ctx, -t: Dr.Tpl, +lo: Nat, +u: Nat, +h: Dr.Tpl, +after: R.True(W.Ctx.after(cx, lo)), f: W.World.fits(w1, t, lo), e: {W.Todos.find(W.World.todos(w1), u) == Some{h} : Maybe<&2, Dr.Tpl>}) -> Pn.Later.on(cx, u):
  match w1 f:
    case Dr.World{+v, _, +td, _, _} Tuple{+d, _}:
      (lo, (after, Pn.find.from(td, v, lo, u, h, d, e)))

# the act end of a run
def act.does(-h: Dr.Chooser, +e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +x: R.Cx, +q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +f: W.World.fits(w, t, lo),
  +b: N.Below(R.Cx.env(x), False{}, fs, R.Cx.frames(x)), i: R.Act.is(Dr.Act.end{ps, e}, x, env)) -> Do.Does(Dr.Coded.driven(Dr.End.code(e, ps, cx, w), h), cx, x, q, p, env, fs):
  match i:
    case Tuple{+gs, Tuple{+d, +k}}:
      {\{Dr.Coded: \{Some: _ => _ => k2 => k2; \{None: _ => k2 => Unit{}; \{}}}; \{}} : @r2: Dr.Coded -> @k2: Coded.does(r2, cx, x, q, p, env, fs) -> Do.Does(Dr.Coded.driven(r2, h), cx, x, q, p, env, fs)}(Dr.End.code(e, ps, cx, w), {\{Dr.End.ret: +a => +i8 => push.does(ps, cx, Fl.Code.ret{a}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.ret{a}, env, fs2}, {\{Tuple: +v => \{Tuple: \{Tuple: d2 => t2 => g2 => atom.use(Fl.Atom.val(env, a), R.Cx.env(x), v, N.End.right(Fl.State{Fl.Code.ret{a}, env, fs2}, x, R.Cx.start(x), q), d2, u2 => e2 => du => (u2, (e2, (True{}, (v, (gs, (False{}, (du, (t2, (b2, g2)))))))))); \{}}; \{}}; \{}} : @i2: R.End.is(Dr.End.ret{a}, x, env, gs) -> N.End.right(Fl.State{Fl.Code.ret{a}, env, fs2}, x, R.Cx.start(x), q)}(i8))); \{Dr.End.eval: +a => +i8 => push.does(ps, cx, Fl.Code.eval{a}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.eval{a}, env, fs2}, {\{Tuple: +v2 => \{Tuple: t3 => g3 => (v2, (gs, (t3, (b2, g3)))); \{}}; \{}} : @i3: R.End.is(Dr.End.eval{a}, x, env, gs) -> N.End.right(Fl.State{Fl.Code.eval{a}, env, fs2}, x, R.Cx.start(x), q)}(i8))); \{Dr.End.app: +z => +g => +a => +i8 => push.does(ps, cx, Fl.Code.app{z, g, a}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.app{z, g, a}, env, fs2}, {\{Tuple: +u3 => \{Tuple: +v3 => \{Tuple: t4 => \{Tuple: t22 => g4 => (u3, (v3, (gs, (t4, (t22, (b2, g4)))))); \{}}; \{}}; \{}}; \{}} : @i4: R.End.is(Dr.End.app{z, g, a}, x, env, gs) -> N.End.right(Fl.State{Fl.Code.app{z, g, a}, env, fs2}, x, R.Cx.start(x), q)}(i8))); \{Dr.End.min: +a => +c => +i8 => push.does(ps, cx, Fl.Code.min{a, c}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.min{a, c}, env, fs2}, {\{Tuple: +u4 => \{Tuple: +v4 => \{Tuple: t5 => \{Tuple: t23 => g5 => (u4, (v4, (gs, (t5, (t23, (b2, g5)))))); \{}}; \{}}; \{}}; \{}} : @i5: R.End.is(Dr.End.min{a, c}, x, env, gs) -> N.End.right(Fl.State{Fl.Code.min{a, c}, env, fs2}, x, R.Cx.start(x), q)}(i8))); \{Dr.End.call: +k4 => +as => +i8 => coded.if(Dr.Info.takes(Dr.Ctx.info(cx, k4), as), w, w1 => Dr.Push.codes(ps, cx, Fl.Code.jump{Nt.Fn.call(k4), as}, w1), cx, x, q, p, env, fs, _ => push.does(ps, cx, Fl.Code.jump{Nt.Fn.call(k4), as}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.jump{Nt.Fn.call(k4), as}, env, fs2}, call.right(k4, as, env, fs2, x, gs, q, i8, calls, b2)))); \{Dr.End.goto: +h3 => +as => +i8 => coded.if(Dr.Tpl.takes(h3, as), w, w1 => Dr.Placed.then(Dr.World.place(w1, h3), cx, u => w2 => Dr.Push.codes(ps, cx, Fl.Code.jump{u, as}, w2)), cx, x, q, p, env, fs, k4 => placed.does(Dr.World.place(w, h3), cx, u => w2 => Dr.Push.codes(ps, cx, Fl.Code.jump{u, as}, w2), h3, t, lo, w, x, q, p, env, fs, F.place.go(w, h3, t, lo, f), +u => w1 => f1 => _ => e1 => push.does(ps, cx, Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, w1, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f1, d, b, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, env, fs2}, {\{Tuple: +vs => \{Tuple: e4 => \{Tuple: +m => \{Tuple: k22 => pl => \{Tuple: o1 => \{Tuple: o2 => \{Tuple: _ => o4 => (vs, (e4, enters.of(Dr.Ctx.fn(cx, u), h3, Fl.Way.run{}, x, q, vs, fs2, gs, m, {\{Dr.Tpl: \{Fl.Way.run: _ => _ => _ => e3 => {==}; \{Fl.Way.fun: +d3 => _ => _ => _ => e3 => Tk.ff({Fl.Way.fun{d3} == Fl.Way.run{} : Fl.Way}, e3); \{Fl.Way.frame: _ => _ => _ => e3 => Tk.ff({Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}, e3); \{Fl.Way.exp: _ => _ => _ => e3 => Tk.ff({Fl.Way.exp{} == Fl.Way.run{} : Fl.Way}, e3); \{}}}}}; \{}} : @h2: Dr.Tpl -> @e3: R.True(Dr.Tpl.takes(h2, as)) -> {R.Tpl.way(h2) == Fl.Way.run{} : Fl.Way}}(h3, k4), o1, o2, o4, k22, pl, b2, Pn.called.not(cx, u, x, m, later.on(w1, cx, t, lo, u, h3, after, f1, e1))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i6: R.End.is(Dr.End.goto{h3, as}, x, env, gs) -> @own2: W.Own(R.Cx.env(x), Dr.Ctx.fn(cx, u), h3) -> N.End.right(Fl.State{Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, env, fs2}, x, R.Cx.start(x), q)}(i8, G.own.find(W.World.todos(w1), u, h3, cx, R.Cx.env(x), e1, own)))))); \{Dr.End.box: +h3 => +as => +i8 => placed.does(Dr.World.place(w, h3), cx, u => w2 => Dr.Push.codes(ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2), h3, t, lo, w, x, q, p, env, fs, F.place.go(w, h3, t, lo, f), +u => w1 => f1 => _ => e1 => push.does(ps, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w1, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f1, d, b, own => calls => +fs2 => b2 => {\{Tuple: +vs2 => \{Tuple: +e5 => \{Tuple: way => \{Tuple: +m2 => \{Tuple: k3 => pl2 => \{Tuple: o12 => \{Tuple: o22 => \{Tuple: _ => o42 => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, env, fs2}, Fl.State{Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}, env, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs2}, fs2}}, Op.push.then(Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}, env, fs2, Fs.Prog.blocks(p), vs2, e5), Kt.ever.zero(x), Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}, env, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs2}, fs2}}, (Fl.Val.rfl{}, ({==}, (False{}, enters.of(Dr.Ctx.fn(cx, u), h3, Fl.Way.frame{}, x, q, Fl.Val.con{Fl.Val.rfl{}, vs2}, fs2, gs, m2, way, o12, o22, o42, k3, pl2, b2, Unit{})))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i7: R.End.is(Dr.End.box{h3, as}, x, env, gs) -> @+own3: W.Own(R.Cx.env(x), Dr.Ctx.fn(cx, u), h3) -> N.Runs(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, env, fs2})}(i8, G.own.find(W.World.todos(w1), u, h3, cx, R.Cx.env(x), e1, own)))); \{Dr.End.stuck: +i8 => (own => calls => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.stuck{}, env, fs}, ({==}, i8))); \{Dr.End.none: +i8 => Unit{}; \{}}}}}}}}}} : @e6: Dr.End -> @+i8: R.End.is(e6, x, env, gs) -> Coded.does(Dr.End.code(e6, ps, cx, w), cx, x, q, p, env, fs)}(e, k))

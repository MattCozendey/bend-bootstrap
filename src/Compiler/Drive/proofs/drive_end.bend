# Drive: the end of a block hands on what K does
# ===============================================
#
# Dr.End.code writes the frames first, one instruction for each, then the last instruction.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Ws
import ./run.bend as N
import ./run_takes.bend as Tk2
import ./run_spec.bend as W
import ./act_spec.bend as A
import ./run_sane.bend as Sn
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

def coded.driven(r: Dr.Coded, -h: Dr.Chooser, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, k: Coded.does(r, cx, x, q, p, env, fs)) -> Do.Does(Dr.Coded.driven(r, h), cx, x, q, p, env, fs):
  match r:
    case Dr.Coded{Some{_}, _}:
      k
    case Dr.Coded{None{}, _}:
      Unit{}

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

# Frames
# ------

# f: a block of the optimizer with the template h
def below.den(+E: D.Env, +f: Nt.Fn, +h: Dr.Tpl, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +gs: List<&2, Cd.Frame>, own: W.Own(E, f, h), b: {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>},
  e: {R.Push.den(Some{vs}, h, E, Some{kf}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}) -> {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}:
  (o1, (o2, _)) = own
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{h}, o1) : {D.Frame.den(_, D.Env.defs(E), D.Fn.gets(E, f), vs, D.Val.den(E, vs), D.Stack.den(E, fs)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(D.Fit, D.Fn.gets(E, f), D.Fit.terms{}, o2) : {D.Frame.den(Some{h}, D.Env.defs(E), _, vs, D.Val.den(E, vs), D.Stack.den(E, fs)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Stack.den(E, fs), Some{kf}, b) : {D.Frame.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, D.Val.den(E, vs), _) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}
  e

# no list goes to it
def below.con(+E: D.Env, +f: Nt.Fn, +h: Dr.Tpl, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +gs: List<&2, Cd.Frame>, +own: W.Own(E, f, h), b: N.Below(E, False{}, fs, kf),
  e: {R.Push.den(Some{vs}, h, E, Some{kf}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, pl: R.Plain(gs)) -> N.Below(E, False{}, Con{Fl.Frame{f, vs}, fs}, gs):
  (_, (_, (o3, o4))) = own
  (b1, b2) = b
  +k = {below.den(E, f, h, vs, fs, kf, gs, own, b1, e) : {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}}
  (k, Tk2.con(E, f, vs, fs, gs, False{}, o3, k, pl, (%Equal.sym(Bool, N.Fn.gives(E, f), False{}, o4) : R.True(N.Stack.takes(E, fs, _)); b2)))

def frame.none(h: Dr.Tpl, xs: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -v: Fl.Val, -G: Type, -gs: List<&2, Cd.Frame>, e: {D.Frame.den(Some{h}, kd, D.Fit.terms{}, v, xs, None{}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}) -> G:
  match h xs:
    case Dr.Tpl{Fl.Way.frame{}, _, _, _} Some{_}:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)
    case Dr.Tpl{Fl.Way.frame{}, _, _, _} None{}:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)
    case Dr.Tpl{Fl.Way.run{}, _, _, _} _:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _} _:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)
    case Dr.Tpl{Fl.Way.exp{}, _, _, _} _:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)

# a frame that is right has its values, and those below it are right
def push.use(vs: Maybe<&2, Fl.Val>, rest: Maybe<&2, List<&2, Cd.Frame>>, +h: Dr.Tpl, +E: D.Env, -G: Type, -gs: List<&2, Cd.Frame>, e: {R.Push.den(vs, h, E, rest) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
  f: @+v: Fl.Val -> @+hs: List<&2, Cd.Frame> -> @+a: {vs == Some{v} : Maybe<&2, Fl.Val>} -> @+b: {rest == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>} -> @+c: {R.Push.den(Some{v}, h, E, Some{hs}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> G) -> G:
  match vs rest:
    case Some{+v} Some{+hs}:
      f(v)(hs)({==})({==})(e)
    case Some{+v} None{}:
      frame.none(h, D.Val.den(E, v), D.Env.defs(E), v, G, gs, e)
    case None{} _:
      Ki.none.some(List<&2, Cd.Frame>, G, gs, e)

# no list goes to the first of the pushes ps
def Firsts(ps: List<&2, Dr.Push>, -gs: List<&2, Cd.Frame>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{_, _}:
      R.Plain(gs)

def firsts.any(ps: List<&2, Dr.Push>, -gs: List<&2, Cd.Frame>, h: R.Plain(gs)) -> Firsts(ps, gs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      h

def firsts.later(ps: List<&2, Dr.Push>, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: {R.Pushes.den(ps, E, env, kf) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, h: R.True(R.Later.fine(ps, E, env, kf))) -> Firsts(ps, hs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      Ws.not.yes(D.Top.waits(hs), (%d : R.True(Bool.not(D.Tops.waits(_))); h))

# c comes after the frames ps, which are gs in K
def push.does(~limits: Cfg.Limits, ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +c: Fl.Code, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +gs: List<&2, Cd.Frame>, +f: W.World.fits(w, t, lo),
  +e: {R.Pushes.den(ps, R.Cx.env(x), env, kf) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, +b: N.Below(R.Cx.env(x), False{}, fs, kf), +fp: Firsts(ps, gs), +tl: R.True(R.Tails(ps, R.Cx.env(x), env, kf)),
  k: @+own: W.Todos.own(W.World.todos(w), cx, R.Cx.env(x)) -> @calls: W.Entries(R.Cx.env(x)) -> @+fs2: List<&2, Fl.Frame> -> @+b: N.Below(R.Cx.env(x), False{}, fs2, gs) -> N.Runs(p, x, R.Cx.start(x), q, Fl.State{c, env, fs2})) ->
  Coded.does(Dr.Push.codes(~limits, ps, cx, c, w), cx, x, q, p, env, fs):
  match ps:
    case Nil{}:
      own => calls => k(own)(calls)(fs)((%Ki.some.inj(List<&2, Cd.Frame>, kf, gs, e) : N.Below(R.Cx.env(x), False{}, fs, _); b))
    case Con{Dr.Push{+h, +as}, +rest}:
      push.use(Fl.Atom.vals(env, as), R.Pushes.den(rest, R.Cx.env(x), env, kf), h, R.Cx.env(x), Coded.does(Dr.Push.codes(~limits, Con{Dr.Push{h, as}, rest}, cx, c, w), cx, x, q, p, env, fs), gs, e,
        vs => hs => e1 => e2 => e3 => placed.does(Dr.World.place(~limits, w, h), cx, u => w1 => Dr.Push.codes(~limits, rest, cx, Fl.Code.push{u, as, c}, w1), h, t, lo, w, x, q, p, env, fs, F.place.go(~limits, w, h, t, lo, f),
          u => w1 => f1 => g1 => e4 => push.does(~limits, rest, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, w1, t, lo, x, q, p, env, fs, kf, hs, f1, e2, b, firsts.later(rest, R.Cx.env(x), env, kf, hs, e2, Tk.and.l(R.Later.fine(rest, R.Cx.env(x), env, kf), R.Tails(rest, R.Cx.env(x), env, kf), tl)), Tk.and.r(R.Later.fine(rest, R.Cx.env(x), env, kf), R.Tails(rest, R.Cx.env(x), env, kf), tl),
            own => calls => fs1 => b1 => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, env, fs1}, Fl.State{c, env, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs1}},
              Op.push.then(Dr.Ctx.fn(cx, u), as, c, env, fs1, Fs.Prog.blocks(p), vs, e1), {==}, Kt.ever.zero(x),
              k(G.own.less(w, w1, cx, R.Cx.env(x), g1, own))(calls)(Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs1})(
                below.con(R.Cx.env(x), Dr.Ctx.fn(cx, u), h, vs, fs1, hs, gs, G.own.find(W.World.todos(w1), u, h, cx, R.Cx.env(x), e4, own), b1, e3, fp))))))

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

def ret.right(+a: Fl.Atom, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, -q: Nat, i: R.End.is(Dr.End.ret{a}, x, env, gs), b: N.Below(R.Cx.env(x), False{}, fs, gs)) -> N.End.right(Fl.State{Fl.Code.ret{a}, env, fs}, x, R.Cx.start(x), q):
  match i:
    case Tuple{+v, Tuple{Tuple{d, t}, g}}:
      atom.use(Fl.Atom.val(env, a), R.Cx.env(x), v, N.End.right(Fl.State{Fl.Code.ret{a}, env, fs}, x, R.Cx.start(x), q), d,
        u => e => du => (u, (e, (True{}, (v, (gs, (False{}, (du, (t, (b, g))))))))))

def eval.right(+a: Fl.Atom, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, -q: Nat, i: R.End.is(Dr.End.eval{a}, x, env, gs), b: N.Below(R.Cx.env(x), False{}, fs, gs)) -> N.End.right(Fl.State{Fl.Code.eval{a}, env, fs}, x, R.Cx.start(x), q):
  match i:
    case Tuple{+v, Tuple{t, g}}:
      (v, (gs, (t, (b, g))))

def app.right(+d: Bool, +f: Fl.Atom, +a: Fl.Atom, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, -q: Nat, i: R.End.is(Dr.End.app{d, f, a}, x, env, gs), b: N.Below(R.Cx.env(x), False{}, fs, gs)) ->
  N.End.right(Fl.State{Fl.Code.app{d, f, a}, env, fs}, x, R.Cx.start(x), q):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{t, Tuple{t2, Tuple{g, hd}}}}}:
      (u, (v, (gs, (t, (t2, (b, (g, hd)))))))

def min.right(+a: Fl.Atom, +c: Fl.Atom, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, -q: Nat, i: R.End.is(Dr.End.min{a, c}, x, env, gs), b: N.Below(R.Cx.env(x), False{}, fs, gs)) ->
  N.End.right(Fl.State{Fl.Code.min{a, c}, env, fs}, x, R.Cx.start(x), q):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{t, Tuple{t2, Tuple{g, hd}}}}}:
      (u, (v, (gs, (t, (t2, (b, (g, hd)))))))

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

def takes.way(h: Dr.Tpl, -as: List<&2, Fl.Atom>, e: R.True(Dr.Tpl.takes(h, as))) -> {R.Tpl.way(h) == Fl.Way.run{} : Fl.Way}:
  match h:
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.fun{+d}, _, _, _}:
      Tk.ff({Fl.Way.fun{d} == Fl.Way.run{} : Fl.Way}, e)
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      Tk.ff({Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}, e)
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      Tk.ff({Fl.Way.exp{} == Fl.Way.run{} : Fl.Way}, e)

# u: the block of h
def goto.right(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, +cx: Dr.Ctx, +u: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, +q: Nat, i: R.End.is(Dr.End.goto{h, as}, x, env, gs), way: {R.Tpl.way(h) == Fl.Way.run{} : Fl.Way},
  own: W.Own(R.Cx.env(x), Dr.Ctx.fn(cx, u), h), l: Pn.Later.on(cx, u), b: N.Below(R.Cx.env(x), False{}, fs, gs)) -> N.End.right(Fl.State{Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, env, fs}, x, R.Cx.start(x), q):
  match i own:
    case Tuple{+vs, Tuple{e, Tuple{+m, Tuple{k, pl}}}} Tuple{o1, Tuple{o2, Tuple{_, o4}}}:
      (vs, (e, enters.of(Dr.Ctx.fn(cx, u), h, Fl.Way.run{}, x, q, vs, fs, gs, m, way, o1, o2, o4, k, pl, b, Pn.called.not(cx, u, x, m, l))))

# the code pushes a frame of h, and gives it a value that it ignores
def box.runs(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, +cx: Dr.Ctx, +u: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +gs: List<&2, Cd.Frame>, +q: Nat, +p: Fs.Prog, i: R.End.is(Dr.End.box{h, as}, x, env, gs), +own: W.Own(R.Cx.env(x), Dr.Ctx.fn(cx, u), h),
  +b: N.Below(R.Cx.env(x), False{}, fs, gs)) -> N.Runs(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, env, fs}):
  match i own:
    case Tuple{+vs, Tuple{+e, Tuple{way, Tuple{+m, Tuple{k, pl}}}}} Tuple{o1, Tuple{o2, Tuple{_, o4}}}:
      Kt.step(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, env, fs}, Fl.State{Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}, env, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs}},
        Op.push.then(Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}, env, fs, Fs.Prog.blocks(p), vs, e), {==}, Kt.ever.zero(x),
        Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}, env, Con{Fl.Frame{Dr.Ctx.fn(cx, u), vs}, fs}},
          (Fl.Val.rfl{}, ({==}, (False{}, enters.of(Dr.Ctx.fn(cx, u), h, Fl.Way.frame{}, x, q, Fl.Val.con{Fl.Val.rfl{}, vs}, fs, gs, m, way, o1, o2, o4, k, pl, b, Unit{}))))))

# The end
# -------

# the block u of the world w1, which grew from w, comes after the first ones
def later.on(w1: Dr.World, +cx: Dr.Ctx, -t: Dr.Tpl, +lo: Nat, +u: Nat, +h: Dr.Tpl, +after: R.True(W.Ctx.after(cx, lo)), f: W.World.fits(w1, t, lo), e: {W.Todos.find(W.World.todos(w1), u) == Some{h} : Maybe<&2, Dr.Tpl>}) -> Pn.Later.on(cx, u):
  match w1 f:
    case Dr.World{+v, _, +td, _, _} Tuple{+d, _}:
      (lo, (after, Pn.find.from(td, v, lo, u, h, d, e)))

# gs: the frames of K below the end, which the pushes ps make on fs
def firsts.use(ps: List<&2, Dr.Push>, -e: Dr.End, -gs: List<&2, Cd.Frame>, h: R.First.plain(ps, e, gs), k: R.End.plain(e, gs) -> R.Plain(gs)) -> Firsts(ps, gs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      k(h)

def takes.gets(s: Cd.Step, -kd: List<&2, Cd.Def>, h: A.Takes(s, kd)) -> Ws.Gets(s):
  match s:
    case Cd.Step.next{_}:
      (_, b) = h
      b
    case Cd.Step.done{_}:
      Unit{}
    case Cd.Step.stuck{}:
      Unit{}
    case Cd.Step.wrong{}:
      Unit{}

def sane.takes(-x: R.Cx, -n: Nat, h: A.Sane(x, n)) -> A.Takes(R.Cx.at(x, n), R.Cx.defs(x)):
  (_, (_, k)) = h
  k

# a value that a block returns is that of a term: so K's frame does not wait for a list
def ret.first(+ps: List<&2, Dr.Push>, -a: Fl.Atom, +x: R.Cx, -env: Fl.Val, +gs: List<&2, Cd.Frame>, real: N.Real(x), i: R.End.is(Dr.End.ret{a}, x, env, gs)) -> Firsts(ps, gs):
  (+v, ((_, t), (+m, (_, (+at, _))))) = i
  firsts.any(ps, gs, Ws.ret.plain(v, gs, t, (%at : Ws.Gets(_); takes.gets(R.Cx.at(x, m), R.Cx.defs(x), sane.takes(x, m, W.run.sane(x, real, m))))))

# ps: the pushes
def end.does(~limits: Cfg.Limits, e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +x: R.Cx, +q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Cd.Frame>, +f: W.World.fits(w, t, lo),
  +d: {R.Pushes.den(ps, R.Cx.env(x), env, R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, +b: N.Below(R.Cx.env(x), False{}, fs, R.Cx.frames(x)), +hm: R.Made(x, R.Cx.frames(x)), +fp: R.First.plain(ps, e, gs), +tl: R.True(R.Tails(ps, R.Cx.env(x), env, R.Cx.frames(x))), +real: N.Real(x), +i: R.End.is(e, x, env, gs)) -> Coded.does(Dr.End.code(~limits, e, ps, cx, w), cx, x, q, p, env, fs):
  match e:
    case Dr.End.ret{+a}:
      push.does(~limits, ps, cx, Fl.Code.ret{a}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, ret.first(ps, a, x, env, gs, real, i), tl, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.ret{a}, env, fs2}, ret.right(a, env, fs2, x, gs, q, i, b2)))
    case Dr.End.eval{+a}:
      push.does(~limits, ps, cx, Fl.Code.eval{a}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, firsts.use(ps, Dr.End.eval{a}, gs, fp, z => z), tl, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.eval{a}, env, fs2}, eval.right(a, env, fs2, x, gs, q, i, b2)))
    case Dr.End.app{+z, +g, +a}:
      push.does(~limits, ps, cx, Fl.Code.app{z, g, a}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, firsts.use(ps, Dr.End.app{z, g, a}, gs, fp, z => z), tl, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.app{z, g, a}, env, fs2}, app.right(z, g, a, env, fs2, x, gs, q, i, b2)))
    case Dr.End.min{+a, +c}:
      push.does(~limits, ps, cx, Fl.Code.min{a, c}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, firsts.use(ps, Dr.End.min{a, c}, gs, fp, z => z), tl, own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.min{a, c}, env, fs2}, min.right(a, c, env, fs2, x, gs, q, i, b2)))
    case Dr.End.call{+k, +as}:
      coded.if(Dr.Info.takes(Dr.Ctx.info(cx, k), as), w, w1 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w1), cx, x, q, p, env, fs,
        _ => push.does(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f, d, b, firsts.use(ps, Dr.End.call{k, as}, gs, fp, z => z), tl,
          own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), as}, env, fs2}, call.right(k, as, env, fs2, x, gs, q, i, calls, b2))))
    case Dr.End.goto{+h, +as}:
      coded.if(Dr.Tpl.takes(h, as), w, w1 => Dr.Placed.then(Dr.World.place(~limits, w1, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2)), cx, x, q, p, env, fs,
        k => placed.does(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2), h, t, lo, w, x, q, p, env, fs, F.place.go(~limits, w, h, t, lo, f),
          u => w1 => f1 => _ => e1 => push.does(~limits, ps, cx, Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, w1, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f1, d, b, firsts.use(ps, Dr.End.goto{h, as}, gs, fp, z => z), tl,
            own => calls => fs2 => b2 => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, env, fs2},
              goto.right(h, as, cx, u, env, fs2, x, gs, q, i, takes.way(h, as, k), G.own.find(W.World.todos(w1), u, h, cx, R.Cx.env(x), e1, own), later.on(w1, cx, t, lo, u, h, after, f1, e1), b2)))))
    case Dr.End.box{+h, +as}:
      placed.does(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2), h, t, lo, w, x, q, p, env, fs, F.place.go(~limits, w, h, t, lo, f),
        u => w1 => f1 => _ => e1 => push.does(~limits, ps, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w1, t, lo, x, q, p, env, fs, R.Cx.frames(x), gs, f1, d, b, firsts.use(ps, Dr.End.box{h, as}, gs, fp, z => z), tl,
          own => calls => fs2 => b2 => box.runs(h, as, cx, u, env, fs2, x, gs, q, p, i, G.own.find(W.World.todos(w1), u, h, cx, R.Cx.env(x), e1, own), b2)))
    case Dr.End.stuck{}:
      own => calls => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.stuck{}, env, fs}, ({==}, (i, Kt.stands.of(x, False{}, fs, R.Cx.frames(x), b, hm))))
    case Dr.End.none{}:
      Unit{}

# the act end of a run
def act.does(~limits: Cfg.Limits, -h: Dr.Chooser, +e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +x: R.Cx, +q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +f: W.World.fits(w, t, lo),
  +b: N.Below(R.Cx.env(x), False{}, fs, R.Cx.frames(x)), +hm: R.Made(x, R.Cx.frames(x)), +real: N.Real(x), i: R.Act.is(Dr.Act.end{ps, e}, x, env)) -> Do.Does(Dr.Coded.driven(Dr.End.code(~limits, e, ps, cx, w), h), cx, x, q, p, env, fs):
  match i:
    case Tuple{+gs, Tuple{d, Tuple{tl, Tuple{fp, k}}}}:
      coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, cx, x, q, p, env, fs, end.does(~limits, e, ps, cx, w, t, lo, after, x, q, p, env, fs, gs, f, d, b, hm, fp, tl, real, k))

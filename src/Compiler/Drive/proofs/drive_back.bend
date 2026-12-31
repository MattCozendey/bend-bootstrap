# Drive: steps that can go back to the plain version
# ==================================================
#
# A guard and a shape write a jump to the plain version of the block at hand. Its number
# is in the world from then on.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_spec.bend as T
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./drive_does.bend as Do
import ./drive_long.bend as Lo

# The world
# ---------

# next: what comes after the code of the jump. The world after it has the block u
def Next(-next: Fl.Code -> Dr.World -> Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Type:
  @+u: Nat -> @+w: Dr.World -> @+f: W.World.fits(w, t, lo) -> @+e: {W.Todos.find(W.World.todos(w), u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>} -> Do.Does(next(Dr.Plain.code(cx, u, t), w), cx, x, q, p, env, fs)

# the world has the number u of the plain version from now on
def plain.put(+u: Nat, +v: Nat, +ms: Dr.Memos, +td: List<&2, Dr.Todo>, +z: Nat, -next: Fl.Code -> Dr.World -> Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>,
  a: R.True(W.Todos.go_down(td, v, lo)), b: W.Memos.fit(ms, td), +e: {W.Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}, k: Next(next, cx, t, lo, x, q, p, env, fs)) -> Do.Does(next(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}), cx, x, q, p, env, fs):
  k(u)(Dr.World{v, ms, td, z, Some{u}})((a, (b, e)))(e)

def plain.new(r: Dr.Placed, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Driven, -lo: Nat, -w0: Dr.World, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, d: F.Placed.fits(r, Dr.Tpl.plain(t), t, lo, w0), k: Next(next, cx, t, lo, x, q, p, env, fs)) ->
  Do.Does(Dr.Plain.new(r, cx, t, next), cx, x, q, p, env, fs):
  match r d:
    case Dr.Placed{+u, Dr.World{+v, +ms, +td, +z, +pl}} Tuple{Tuple{a, Tuple{b, _}}, Tuple{_, e}}:
      plain.put(u, v, ms, td, z, next, cx, t, lo, x, q, p, env, fs, a, b, e, k)

def plain.does(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Driven, +lo: Nat, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, f: W.World.fits(w, t, lo), k: Next(next, cx, t, lo, x, q, p, env, fs)) ->
  Do.Does(Dr.Plain.jump(~limits, w, cx, t, next), cx, x, q, p, env, fs):
  match w f:
    case Dr.World{+v, +ms, +td, +z, Some{+u}} Tuple{a, Tuple{b, e}}:
      plain.put(u, v, ms, td, z, next, cx, t, lo, x, q, p, env, fs, a, b, e, k)
    case Dr.World{+v, +ms, +td, +z, None{}} +f0:
      plain.new(Dr.World.place(~limits, Dr.World{v, ms, td, z, None{}}, Dr.Tpl.plain(t)), cx, t, next, lo, Dr.World{v, ms, td, z, None{}}, x, q, p, env, fs, F.place.go(~limits, Dr.World{v, ms, td, z, None{}}, Dr.Tpl.plain(t), t, lo, f0), k)

# Guards
# ------

# back: what the jump does; go: what the code after the guard does
def guard.if(yes: Bool, -r: Dr.Driven, -no: Fl.Code, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -s: Dr.St, i: R.Data.if(yes, R.Right(s, x, env), Unit), back: N.Runs(p, x, R.Cx.start(x), q, Fl.State{no, env, fs}),
  go: @+h: R.Right(s, x, env) -> Do.Does(r, cx, x, q, p, env, fs)) -> Do.If(yes, Do.Does(r, cx, x, q, p, env, fs), N.Runs(p, x, R.Cx.start(x), q, Fl.State{no, env, fs})):
  match yes:
    case True{}:
      go(i)
    case False{}:
      back

def guard.back(v: Maybe<&2, Fl.Val>, r: Dr.Driven, +t: Nt.Num, +a: Fl.Atom, +no: Fl.Code, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -s: Dr.St, +e: {Fl.Atom.val(env, a) == v : Maybe<&2, Fl.Val>}, i: R.Guard.is(v, t, x, env, s),
  back: N.Runs(p, x, R.Cx.start(x), q, Fl.State{no, env, fs}), go: @+h: R.Right(s, x, env) -> Do.Does(r, cx, x, q, p, env, fs)) -> Do.Does(Dr.Driven.guard(t, a, no, r), cx, x, q, p, env, fs):
  match v:
    case Some{+u}:
      (+k, j) = i
      Do.guard.does(Fl.Val.is_num(t, u), r, t, a, no, cx, x, q, p, env, fs, u, e, k, {==}, guard.if(Fl.Val.is_num(t, u), r, no, cx, x, q, p, env, fs, s, j, back, go))
    case None{}:
      Empty.absurd(Do.Does(Dr.Driven.guard(t, a, no, r), cx, x, q, p, env, fs), i)

# Forks
# -----

# what the relation says of a way gives what the two branches do. K is stuck where a
# constructor has other fields
def way.paths(w: R.Way, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, -p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -s: Dr.St, -m: Dr.St, i: R.Way.is(w, x, env, s, m), g: Lo.Going(w, env0),
  +hs: N.Stands(R.Cx.env(x), fs), yes: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+h: R.Right(s, x, env2) -> Do.Does(r, cx, x, q, p, env2, fs),
  no: @+h: R.Right(m, x, env) -> @+w: Dr.World -> @+c: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Do.Does(next(w, c), cx, x, q, p, env, fs)) -> Do.Paths(w, r, next, Fl.Code.stuck{}, t, lo, cx, x, q, p, env, fs):
  match w:
    case R.Way.yes{+env2}:
      yes(env2)(g)(i)
    case R.Way.no{}:
      no(i)
    case R.Way.other{}:
      Kt.end(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.stuck{}, env, fs}, ({==}, (i, hs)))
    case R.Way.stuck{}:
      i
    case R.Way.wrong{}:
      i

# Shapes
# ------

# n: how many fields the optimizer took; vs: those of the constructor
def hit.paths(same: Bool, full: Bool, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -o: Fl.Code, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +vs: Fl.Val, +a: Fl.Atom, +k: List<&2, Word(8n)>,
  +j: Nat, +y: Nat, +z: Nat, +s: Dr.St, -m: Dr.St, +n: Nat, e: {Nat.is_eq(n, Fl.Val.length(vs)) == full : Bool}, i: R.Shape.hit(same, x, env, vs, a, k, j, y, z, s, m), l: T.Longer(env0, env), back: N.Runs(p, x, R.Cx.start(x), q, Fl.State{o, env, fs}),
  yes: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+h: R.Right(Dr.St.shaped(s, a, k, j, y, z, n), x, env2) -> Do.Does(r, cx, x, q, p, env2, fs),
  no: @+h: R.Right(m, x, env) -> @+w: Dr.World -> @+c: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Do.Does(next(w, c), cx, x, q, p, env, fs)) ->
  Do.Paths(R.Way.hit(same, full, env, vs), r, next, o, t, lo, cx, x, q, p, env, fs):
  match same full:
    case True{} True{}:
      yes(Fl.Val.append(env, vs))(Lo.longer.append(env0, env, vs, l))((%Equal.sym(Nat, n, Fl.Val.length(vs), G.nat.eq(n, Fl.Val.length(vs), e)) : R.Right(Dr.St.shaped(s, a, k, j, y, z, _), x, Fl.Val.append(env, vs)); i))
    case True{} False{}:
      back
    case False{} _:
      no(i)

def view.paths(v: Maybe<&2, Fl.View>, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -o: Fl.Code, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +a: Fl.Atom, +k: List<&2, Word(8n)>,
  +j: Nat, +y: Nat, +z: Nat, +s: Dr.St, -m: Dr.St, +n: Nat, i: R.Shape.view(v, x, env, a, k, j, y, z, s, m), l: T.Longer(env0, env), back: N.Runs(p, x, R.Cx.start(x), q, Fl.State{o, env, fs}),
  yes: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+h: R.Right(Dr.St.shaped(s, a, k, j, y, z, n), x, env2) -> Do.Does(r, cx, x, q, p, env2, fs),
  no: @+h: R.Right(m, x, env) -> @+w: Dr.World -> @+c: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Do.Does(next(w, c), cx, x, q, p, env, fs)) ->
  Do.Paths(R.Way.view(v, k, n, env), r, next, o, t, lo, cx, x, q, p, env, fs):
  match v:
    case Some{Fl.View{+b, +vs}}:
      hit.paths(Sd.Name.is_eq(b, k), Nat.is_eq(n, Fl.Val.length(vs)), r, next, o, t, lo, cx, x, q, p, env0, env, fs, vs, a, k, j, y, z, s, m, n, {==}, i, l, back, yes, no)
    case None{}:
      i

def odd.paths(same: Bool, -r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -o: Fl.Code, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -m: Dr.St, i: R.Data.if(same, Unit, R.Right(m, x, env)),
  back: N.Runs(p, x, R.Cx.start(x), q, Fl.State{o, env, fs}), no: @+h: R.Right(m, x, env) -> @+w: Dr.World -> @+c: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Do.Does(next(w, c), cx, x, q, p, env, fs)) ->
  Do.Paths(R.Way.hit(same, False{}, env, Fl.Val.nil{}), r, next, o, t, lo, cx, x, q, p, env, fs):
  match same:
    case True{}:
      back
    case False{}:
      no(i)

# back: what the plain version does
def arm.paths(v: Maybe<&2, Fl.Val>, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -o: Fl.Code, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +a: Fl.Atom, +k: List<&2, Word(8n)>,
  +j: Nat, +y: Nat, +z: Nat, +s: Dr.St, -m: Dr.St, +n: Nat, i: R.Shape.is(v, x, env, a, k, j, y, z, s, m), l: T.Longer(env0, env), back: N.Runs(p, x, R.Cx.start(x), q, Fl.State{o, env, fs}),
  yes: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+h: R.Right(Dr.St.shaped(s, a, k, j, y, z, n), x, env2) -> Do.Does(r, cx, x, q, p, env2, fs),
  no: @+h: R.Right(m, x, env) -> @+w: Dr.World -> @+c: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Do.Does(next(w, c), cx, x, q, p, env, fs)) ->
  Do.Paths(R.Way.arm(v, k, n, env), r, next, o, t, lo, cx, x, q, p, env, fs):
  match v:
    case Some{Fl.Val.odd{+b}}:
      odd.paths(Sd.Name.is_eq(b, k), r, next, o, t, lo, cx, x, q, p, env, fs, m, i, back, no)
    case Some{Fl.Val.lab{+b}}:
      view.paths(Fl.Val.view(Fl.Val.lab{b}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.rfl{}}:
      view.paths(Fl.Val.view(Fl.Val.rfl{}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.opq{}}:
      view.paths(Fl.Val.view(Fl.Val.opq{}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.tup{+b, +c, +d}}:
      view.paths(Fl.Val.view(Fl.Val.tup{b, c, d}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.ctor{+b, +c}}:
      view.paths(Fl.Val.view(Fl.Val.ctor{b, c}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.nat{+b}}:
      view.paths(Fl.Val.view(Fl.Val.nat{b}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.u32{+b}}:
      view.paths(Fl.Val.view(Fl.Val.u32{b}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.word{+b, +c}}:
      view.paths(Fl.Val.view(Fl.Val.word{b, c}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.fun{+b, +c}}:
      view.paths(Fl.Val.view(Fl.Val.fun{b, c}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.exp{+b, +c}}:
      view.paths(Fl.Val.view(Fl.Val.exp{b, c}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.nil{}}:
      view.paths(Fl.Val.view(Fl.Val.nil{}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case Some{Fl.Val.con{+b, +c}}:
      view.paths(Fl.Val.view(Fl.Val.con{b, c}), r, next, o, t, lo, cx, x, q, p, env0, env, fs, a, k, j, y, z, s, m, n, i, l, back, yes, no)
    case None{}:
      Empty.absurd(Do.Paths(R.Way.arm(None{}, k, n, env), r, next, o, t, lo, cx, x, q, p, env, fs), i)

# Drive: a block ends with a value
# ================================
#
# The first frame gets it, and K gives its value to the first frame of K. A frame that waits
# for a list gets one (run.bend: Stack.takes). With no frame the turn is over.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as K
import ./run.bend as N
import ./run_spec.bend as S
import ./prog_homes.bend as H
import ./prog_within.bend as Pw
import ./step_enter.bend as En
# the laws of other packages that the proofs use are filled in these files
import ./tab_start.bend as St

# no frame waits for it: the value u is no list
def last.term(g: Bool, -u: Cd.Val, w: R.True(D.Val.fits(D.Fit.sort(g), u)), h: R.True(Bool.not(g))) -> R.True(Ks.Val.is_term(u)):
  match g:
    case True{}:
      K.ff(R.True(Ks.Val.is_term(u)), h)
    case False{}:
      w

# the frame waits (b) for what u is (g)
def waits.fit(b: Bool, g: Bool, -u: Cd.Val, h: R.True(Cd.Bool.is_eq(b, g)), w: R.True(D.Val.fits(D.Fit.sort(g), u))) -> R.True(D.Val.fits(D.Fit.sort(b), u)):
  match b g:
    case True{} True{}:
      w
    case False{} False{}:
      w
    case True{} False{}:
      K.ff(R.True(D.Val.fits(1n, u)), h)
    case False{} True{}:
      K.ff(R.True(Ks.Val.is_term(u)), h)

# what T.ret.starts says of the first frame, with the block f and the values env, and the
# frames rest after it
def Starts(-E: D.Env, -f: Nt.Fn, -env: Fl.Val, -rest: List<&2, Fl.Frame>, -u: Cd.Val, -hs: List<&2, Cd.Frame>) -> Type:
  Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, List<&2, Cd.Frame>, kf =>
    R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.frame{} : Fl.Way},
      R.P4({Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, {D.Stack.den(E, rest) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>},
        {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, env, kf) == Some{Cd.Step.ret(u, hs)} : Maybe<&2, Cd.Step>}, T.Fits(t, E, env, kf, R.Hands(u, hs))))>>

def called.not(-w: Fl.Way, -f: Nt.Fn, -x: R.Cx, -m: Nat, e: {w == Fl.Way.frame{} : Fl.Way}) -> N.Called(w, f, x, m):
  %Equal.sym(Fl.Way, w, Fl.Way.frame{}, e) : N.Called(_, f, x, m)
  Unit{}

def frame.starts(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +env: Fl.Val, +rest: List<&2, Fl.Frame>, +u: Cd.Val, +hs: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), k: R.True(N.Stack.takes(R.Cx.env(x), rest, N.Fn.gives(R.Cx.env(x), f))),
  s: Starts(R.Cx.env(x), f, env, rest, u, hs), g: N.Gets(x, n, Cd.Step.ret(u, hs), 4n, R.Hands(u, hs))) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Fl.Way.frame{}, env, rest), p, x, n, q):
  (+t, (+kf, (+e, (+way, (count, (d, (pos, fit))))))) = s
  (+m, (l, (at, held))) = g
  En.enter.right(p, x, f, t, Fl.Way.frame{}, env, rest, kf, n, m, q, En.found(p, R.Cx.env(x), has, f, t, hf, e), way, count, En.later.mk(n, m, q, N.Rank.of(f, t), l),
    (e, ((d, k), (En.place.mk(D.Fn.gets(R.Cx.env(x), f), t, x, m, env, kf, R.Hands(u, hs), Cd.Step.ret(u, hs), at, pos, fit, held), called.not(R.Tpl.way(t), f, x, m, way)))))

# the turn ends with v
def done.right(+x: R.Cx, -p: Fs.Prog, +v: Fl.Val, +u: Cd.Val, -kf: List<&2, Cd.Frame>, -n: Nat, -q: Nat, d: R.Is(D.Val.den(R.Cx.env(x), v), u), e: {Some{Nil{}} == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}, t: R.True(Ks.Val.is_term(u)),
  g: N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.done{v}, p, x, n, q):
  (+m, (_, (at, _))) = g
  (m, (u, (d, (t, (%Equal.sym(List<&2, Cd.Frame>, Nil{}, kf, K.some.inj(List<&2, Cd.Frame>, Nil{}, kf, e)) : {R.Cx.at(x, m) == Cd.Step.ret(u, _) : Cd.Step}; at)))))

def ret.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +v: Fl.Val, fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +d: R.Is(D.Val.den(R.Cx.env(x), v), u),
  +i: Bool, +j: R.True(D.Val.fits(D.Fit.sort(i), u)), b: N.Below(R.Cx.env(x), i, fs, kf), g: N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.ret(Fs.Prog.blocks(p), v, fs), p, x, n, q):
  match fs:
    case Nil{}:
      (e, t) = b
      done.right(x, p, v, u, kf, n, q, d, e, last.term(i, u, j, t), g)
    case Con{Fl.Frame{+f, +vs}, +rest}:
      (e, +t) = b
      +E = R.Cx.env(x)
      +w = Cd.Bool.is_eq(N.Fn.waits(E, f), i)
      +k = N.Stack.takes(E, rest, N.Fn.gives(E, f))
      frame.starts(p, x, has, f, Fl.Val.con{v, vs}, rest, u, kf, n, q, K.and.l(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), K.and.l(Bool.and(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), H.Frames.in(rest, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), h)),
        K.and.r(w, k, t), T.ret.starts(E, f, vs, rest, kf, e, v, u, d, waits.fit(N.Fn.waits(E, f), i, u, K.and.l(w, k, t), j)), g)

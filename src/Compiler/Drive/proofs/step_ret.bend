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

# what T.ret.starts says of the first frame, with the block f and the values env, and the
# frames rest after it
def Starts(-E: D.Env, -f: Nt.Fn, -env: Fl.Val, -rest: List<&2, Fl.Frame>, -u: Cd.Val, -hs: List<&2, Cd.Frame>) -> Type:
  Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, List<&2, Cd.Frame>, kf =>
    R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.frame{} : Fl.Way},
      R.P4({Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, {D.Stack.den(E, rest) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>},
        {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, env, kf) == Some{Cd.Step.ret(u, hs)} : Maybe<&2, Cd.Step>}, T.Fits(t, E, env, kf, R.Hands(u, hs))))>>

def ret.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +v: Fl.Val, fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +d: R.Is(D.Val.den(R.Cx.env(x), v), u),
  +i: Bool, +j: R.True(D.Val.fits(D.Fit.sort(i), u)), b: N.Below(R.Cx.env(x), i, fs, kf), g: N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.ret(Fs.Prog.blocks(p), v, fs), p, x, n, q):
  match fs:
    case Nil{}:
      (e, t) = b
      (+m2, (_, (at2, _))) = g
      (m2, (u, (d, (last.term(i, u, j, t), (%Equal.sym(List<&2, Cd.Frame>, Nil{}, kf, K.some.inj(List<&2, Cd.Frame>, Nil{}, kf, e)) : {R.Cx.at(x, m2) == Cd.Step.ret(u, _) : Cd.Step}; at2)))))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      (e, +t) = b
      +E = R.Cx.env(x)
      +w = Cd.Bool.is_eq(N.Fn.waits(E, f), i)
      +k = N.Stack.takes(E, rest, N.Fn.gives(E, f))
      {\{Tuple: +t2 => \{Tuple: +kf2 => \{Tuple: +e2 => \{Tuple: +way => \{Tuple: count => \{Tuple: d2 => \{Tuple: pos => fit => \{Tuple: +m => \{Tuple: l => \{Tuple: at => held => En.enter.right(p, x, f, t2, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, kf2, n, m, q, En.found(p, R.Cx.env(x), has, f, t2, K.and.l(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), K.and.l(Bool.and(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), H.Frames.in(rest, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), h)), e2), way, count, En.later.mk(n, m, q, N.Rank.of(f, t2), l), (e2, ((d2, K.and.r(w, k, t)), (En.place.mk(D.Fn.gets(R.Cx.env(x), f), t2, x, m, Fl.Val.con{v, vs}, kf2, R.Hands(u, kf), Cd.Step.ret(u, kf), at, pos, fit, held), (%Equal.sym(Fl.Way, R.Tpl.way(t2), Fl.Way.frame{}, way) : N.Called(_, f, x, m); Unit{}))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s2: Starts(R.Cx.env(x), f, Fl.Val.con{v, vs}, rest, u, kf) -> @g3: N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf)) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest), p, x, n, q)}(T.ret.starts(E, f, vs, rest, kf, e, v, u, d, {\{True: \{True: h2 => w2 => w2; \{False: h2 => w2 => K.ff(R.True(D.Val.fits(1n, u)), h2); \{}}}; \{False: \{False: h2 => w2 => w2; \{True: h2 => w2 => K.ff(R.True(Ks.Val.is_term(u)), h2); \{}}}; \{}}} : @b2: Bool -> @g2: Bool -> @h2: R.True(Cd.Bool.is_eq(b2, g2)) -> @w2: R.True(D.Val.fits(D.Fit.sort(g2), u)) -> R.True(D.Val.fits(D.Fit.sort(b2), u))}(N.Fn.waits(E, f), i, K.and.l(w, k, t), j)), g)

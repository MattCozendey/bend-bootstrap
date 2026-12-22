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
import ./tab_start.bend as St

def not.not(b: Bool, h: R.True(Bool.not(Bool.not(b)))) -> R.True(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

# l: the frame can get lists; c: it gets a term
def waits.fit(l: Bool, b: Bool, c: Bool, h: R.True(Cd.Bool.is_eq(Bool.and(l, b), Bool.not(c)))) -> R.True(Bool.or(l, c)):
  match l b c:
    case True{} _ _:
      {==}
    case False{} _ True{}:
      {==}
    case False{} _ False{}:
      h

# what T.ret.starts says of the first frame, with the block f and the values env, and the
# frames rest after it
def Starts(-E: D.Env, -f: Nt.Fn, -env: Fl.Val, -rest: List<&2, Fl.Frame>, -u: Cd.Val, -hs: List<&2, Cd.Frame>) -> Type:
  Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, List<&2, Cd.Frame>, kf =>
    R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.frame{} : Fl.Way},
      R.P4({Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, {D.Stack.den(E, rest) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>},
        {D.Tpl.pos.if(D.Fn.gets_lists(E, f), t, E, env, kf) == Some{Cd.Step.ret(u, hs)} : Maybe<&2, Cd.Step>}, T.Fits(t, E, env, kf, R.Hands(u, hs))))>>

def called.not(-w: Fl.Way, -f: Nt.Fn, -x: R.Cx, -m: Nat, e: {w == Fl.Way.frame{} : Fl.Way}) -> N.Called(w, f, x, m):
  %Equal.sym(Fl.Way, w, Fl.Way.frame{}, e) : N.Called(_, f, x, m)
  Unit{}

def frame.starts(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +env: Fl.Val, +rest: List<&2, Fl.Frame>, +u: Cd.Val, +hs: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Prog.parts(p))), k: R.True(N.Stack.takes(R.Cx.env(x), rest, N.Fn.gives(R.Cx.env(x), f))),
  s: Starts(R.Cx.env(x), f, env, rest, u, hs), g: N.Gets(x, n, Cd.Step.ret(u, hs), 4n, R.Hands(u, hs))) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Fl.Way.frame{}, env, rest), p, x, n, q):
  (+t, (+kf, (+e, (+way, (count, (d, (pos, fit))))))) = s
  (+m, (l, (at, held))) = g
  En.enter.right(p, x, f, t, Fl.Way.frame{}, env, rest, kf, n, m, q, En.found(p, R.Cx.env(x), has, f, t, hf, e), way, count, En.later.mk(n, m, q, N.Rank.of(f, t), l),
    (e, ((d, k), (En.place.mk(D.Fn.gets_lists(R.Cx.env(x), f), t, x, m, env, kf, R.Hands(u, hs), Cd.Step.ret(u, hs), at, pos, fit, held), called.not(R.Tpl.way(t), f, x, m, way)))))

# the turn ends with v
def done.right(+x: R.Cx, -p: Fs.Prog, +v: Fl.Val, +u: Cd.Val, -kf: List<&2, Cd.Frame>, -n: Nat, -q: Nat, d: R.Is(D.Val.den(R.Cx.env(x), v), u), e: {Some{Nil{}} == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}, t: R.True(Ks.Val.is_term(u)),
  g: N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.done{v}, p, x, n, q):
  (+m, (_, (at, _))) = g
  (m, (u, (d, (t, (%Equal.sym(List<&2, Cd.Frame>, Nil{}, kf, K.some.inj(List<&2, Cd.Frame>, Nil{}, kf, e)) : {R.Cx.at(x, m) == Cd.Step.ret(u, _) : Cd.Step}; at)))))

def ret.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +v: Fl.Val, fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pw.FsIn(fs, S.Prog.parts(p)), +d: R.Is(D.Val.den(R.Cx.env(x), v), u),
  b: N.Below(R.Cx.env(x), Bool.not(Ks.Val.is_term(u)), fs, kf), g: N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.ret(Fs.Prog.blocks(p), v, fs), p, x, n, q):
  match fs:
    case Nil{}:
      (e, t) = b
      done.right(x, p, v, u, kf, n, q, d, e, not.not(Ks.Val.is_term(u), t), g)
    case Con{Fl.Frame{+f, +vs}, +rest}:
      (e, +t) = b
      +E = R.Cx.env(x)
      +w = Cd.Bool.is_eq(N.Fn.waits(E, f), Bool.not(Ks.Val.is_term(u)))
      +k = N.Stack.takes(E, rest, N.Fn.gives(E, f))
      frame.starts(p, x, has, f, Fl.Val.con{v, vs}, rest, u, kf, n, q, K.and.l(H.Fn.in(f, S.Prog.parts(p)), H.Val.in(vs, S.Prog.parts(p)), K.and.l(Bool.and(H.Fn.in(f, S.Prog.parts(p)), H.Val.in(vs, S.Prog.parts(p))), H.Frames.in(rest, S.Prog.parts(p)), h)),
        K.and.r(w, k, t), T.ret.starts(E, f, vs, rest, kf, e, v, u, d, waits.fit(D.Fn.gets_lists(E, f), N.Fn.said(f, z => N.Specs.waits(N.Env.specs(E), f)), Ks.Val.is_term(u), K.and.l(w, k, t))), g)
